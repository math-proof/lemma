/**
 * Relocate one `instance` declaration to its canonical path.
 *
 *   node scripts/instanceMove.js --instance <name|@line> \
 *     [--to <Module.Path>] [--dry-run|--no-build|--build-all] <file.lean>
 *
 * A file may contain several instances and theorems, so this moves one AST
 * declaration (plus its docstring/attributes), not the whole module. The
 * source keeps a public import of the target for non-private instances:
 * downstream declarations may use the instance through typeclass synthesis
 * without ever mentioning its generated name. When that move leaves no
 * declaration, the source is deleted and each direct importer receives the
 * source's public imports in its place.
 */
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { spawnSync } from "node:child_process";
import { importEntries } from "./prune_import.js";
import { REPO_ROOT, fileExists } from "../server/lean/modulePath.js";
import { cls } from "./lemmaSection.js";
import { unwrappedCommand } from "./defPath.js";
import {
  collapseBlankRun,
  ensureImport,
  expandImportOnlyModule,
  extractDefBlock,
  insertIntoNamespaceBody,
  insertPreambleOpens,
  isImportOnly,
  minimizeCompiled,
  moduleDependsOn,
  moveContext,
  namespaceEndLine,
  nextSiblingLine,
  normalizeModuleHeader,
  precedingDocLine,
  pruneEmptyParents,
} from "./defMove.js";
import { compileInstanceSource, instancePaths } from "./instancePath.js";

function topChildren(ast) {
  return ast?.args || [];
}

function isInstanceNode(node) {
  return cls(unwrappedCommand(node)) === "LeanInstance";
}

function instanceMatches(info, selector) {
  if (!selector) return false;
  if (/^@\d+$/.test(selector)) return info.line === Number(selector.slice(1));
  return info.name === selector || info.name?.split(".").at(-1) === selector;
}

function findInstance(abs, source, selector) {
  const report = instancePaths(abs, { source });
  const matches = report.instances.filter((info) => instanceMatches(info, selector));
  if (matches.length !== 1) {
    const choices = report.instances
      .map((info) => `${info.name || "(anonymous)"}@${info.line}`)
      .join(", ");
    throw new Error(`--instance must match exactly one declaration (matched ${matches.length}); available: ${choices}`);
  }
  return { info: matches[0], report };
}

function isPrivateInstance(block) {
  return /\bprivate\s+(?:(?:noncomputable|unsafe|partial)\s+)*instance\b/.test(block);
}

export function instanceMoveBlock(context, block) {
  const bodyOpens = context.scopedOpens ?? context.opens;
  const body = [...bodyOpens.map((open) => `${open} in`), block.trimEnd()].join("\n");
  if (!context.variables?.length) return body;
  return [
    "section",
    "",
    ...context.variables,
    "",
    body,
    "",
    "end",
  ].join("\n");
}

/**
 * @param {string} filePath source `.lean`
 * @param {string} selector instance name, full name, or `@<line>`
 * @param {{ dryRun?: boolean, build?: boolean, buildAll?: boolean, to?: string }} [options]
 */
export function moveInstance(filePath, selector, options = {}) {
  const abs = path.resolve(filePath);
  const source = fs.readFileSync(abs, "utf8");
  const { info } = findInstance(abs, source, selector);
  if (!info.expected && !options.to) {
    return { moved: false, reason: "could not classify a canonical path", info };
  }
  const expected = options.to
    ? options.to.replace(/\.lean$/, "").replace(/^Instance\./, "Instance/").replaceAll(".", "/") + ".lean"
    : info.expected;
  const targetRel = expected.startsWith("Instance/") ? expected : `Instance/${expected}`;
  const targetAbs = path.join(REPO_ROOT, targetRel);
  if (path.resolve(targetAbs) === abs) {
    return { moved: false, reason: "target equals source", info };
  }
  if (fileExists(targetAbs)) {
    throw new Error(`${targetRel} already exists; merge that file or choose --to <Module.Path>`);
  }

  const ast = compileInstanceSource(source);
  const children = topChildren(ast);
  const index = children.findIndex((command) => isInstanceNode(command) && unwrappedCommand(command).line === info.line);
  if (index < 0) throw new Error(`instance ${selector} not found at line ${info.line}`);

  const lines = source.split("\n");
  const docLine = precedingDocLine(children, index);
  const nextLine = nextSiblingLine(children, index, lines);
  const { startIdx, endIdx, block } = extractDefBlock(source, children[index].line, docLine, nextLine);
  const context = moveContext(children, index, source);
  const bodyBlock = instanceMoveBlock(context, block);
  const trimmedBlock = context.namespace
    ? [`namespace ${context.namespace}`, "", bodyBlock, "", `end ${context.namespace}`].join("\n")
    : bodyBlock;

  const newSource = collapseBlankRun(
    [...lines.slice(0, startIdx), ...lines.slice(endIdx)],
    startIdx,
  ).join("\n");

  const targetModule = targetRel.replace(/\.lean$/, "").replaceAll("/", ".");
  const sourceModule = info.actual.replace(/\.lean$/, "").replaceAll("/", ".");
  const sourceIsModule = /^\s*module\s*$/m.test(source);
  const isPrivate = isPrivateInstance(block);
  // Instance synthesis is implicit: keep importing the target even when no
  // remaining source text mentions the instance name. Non-private instances
  // use a public bridge so existing importers keep seeing the same instances.
  const publicBridge = sourceIsModule && !isPrivate;
  const sourceWithImport = normalizeModuleHeader(ensureImport(newSource, targetModule, publicBridge));

  const created = !fileExists(targetAbs);
  const existingTarget = created ? null : fs.readFileSync(targetAbs, "utf8");
  let targetSource = existingTarget ?? (sourceIsModule ? "module\n@[expose] public section\n" : "");
  for (const entry of importEntries(source)) {
    if (moduleDependsOn(entry.module, targetModule)) continue;
    if (importEntries(targetSource).some((other) => other.module === entry.module && other.prefix === entry.prefix)) continue;
    const targetLines = targetSource.split("\n");
    const last = importEntries(targetSource).at(-1)?.index ??
      targetLines.findIndex((line) => /^\s*module\s*$/.test(line));
    targetLines.splice(last + 1, 0, entry.line);
    targetSource = targetLines.join("\n");
  }
  if (context.topOpens.length) targetSource = insertPreambleOpens(targetSource, context.topOpens);
  const namespaceEnd = existingTarget && context.namespace
    ? namespaceEndLine(targetSource, context.namespace)
    : null;
  const merged = namespaceEnd
    ? insertIntoNamespaceBody(targetSource, namespaceEnd, bodyBlock)
    : targetSource.trimEnd() + "\n\n" + trimmedBlock;
  let targetText = normalizeModuleHeader(merged.trimEnd() + "\n");
  const minimized = minimizeCompiled(
    sourceWithImport, targetText, path.relative(REPO_ROOT, abs), targetRel,
    { existingTarget, targetModule, original: source, minimizeSource: false },
  );
  targetText = minimized.target;
  const targetImports = importEntries(targetText).map((entry) => entry.module);
  // The last instance left only imports and comments. Delete the umbrella and
  // give each direct importer the public imports it was seeing through it,
  // including the instance just moved.
  const retire = !isPrivate && isImportOnly(newSource);
  const callers = retire ? expandImportOnlyModule(sourceModule, sourceWithImport) : null;
  if (retire && !callers) {
    throw new Error(`Cannot retire ${sourceModule}: an importer uses an import form that cannot be rewritten`);
  }

  let buildResult = null;
  if (!options.dryRun) {
    const edits = [
      { abs: targetAbs, original: existingTarget, updated: targetText },
      ...(callers ?? []),
      { abs, original: source, updated: callers ? null : sourceWithImport },
    ];
    const applied = [];
    try {
      for (const edit of edits) {
        if (edit.updated === null) {
          fs.unlinkSync(edit.abs);
        } else {
          fs.mkdirSync(path.dirname(edit.abs), { recursive: true });
          fs.writeFileSync(edit.abs, edit.updated, "utf8");
        }
        applied.push(edit);
      }
      if (options.build !== false) {
        const modules = [
          targetModule,
          ...(callers ? callers.map((caller) => caller.module) : [sourceModule]),
        ];
        const result = spawnSync("lake", options.buildAll ? ["build"] : ["build", ...modules], {
          cwd: REPO_ROOT,
          env: { ...process.env, LEAN_NUM_THREADS: '2' },
          encoding: "utf8",
          maxBuffer: 200 * 1024 * 1024,
        });
        buildResult = {
          ok: result.status === 0,
          status: result.status,
          output: [result.error?.message, result.stdout, result.stderr].filter(Boolean).join("\n"),
        };
        if (!buildResult.ok) throw new Error(`lake build failed; restoring the original files.\n${buildResult.output}`);
      }
    } catch (error) {
      for (const edit of applied.reverse()) {
        if (edit.original === null) {
          if (fileExists(edit.abs)) fs.unlinkSync(edit.abs);
        } else {
          fs.writeFileSync(edit.abs, edit.original, "utf8");
        }
      }
      throw error;
    }
    if (callers) pruneEmptyParents(path.dirname(abs));
  }

  return {
    moved: true,
    dryRun: !!options.dryRun,
    created,
    info,
    from: info.actual,
    to: targetRel,
    sourceModule,
    targetModule,
    block: trimmedBlock,
    imports: targetImports,
    retired: callers !== null,
    callers: callers?.map((caller) => caller.file) ?? [],
    ...(options.dryRun ? { source: sourceWithImport, target: targetText } : {}),
    build: buildResult,
  };
}

/**
 * Delete an instance module that no longer declares an instance, and rewrite
 * each direct importer to the public imports that module was re-exporting.
 * @param {string} filePath
 * @param {{ dryRun?: boolean, build?: boolean, buildAll?: boolean }} [options]
 */
export function retireImportOnlyInstance(filePath, options = {}) {
  const abs = path.resolve(filePath);
  const source = fs.readFileSync(abs, "utf8");
  if (!isImportOnly(source)) {
    throw new Error(`${filePath} still has a declaration; move the last instance instead`);
  }
  const sourceModule = path.relative(REPO_ROOT, abs).replace(/\.lean$/, "").replaceAll(path.sep, ".");
  const callers = expandImportOnlyModule(sourceModule, source);
  if (!callers) {
    throw new Error(`Cannot retire ${sourceModule}: an importer uses an import form that cannot be rewritten`);
  }
  let buildResult = null;
  if (!options.dryRun) {
    const edits = [
      ...callers,
      { abs, original: source, updated: null },
    ];
    const applied = [];
    try {
      for (const edit of edits) {
        if (edit.updated === null) fs.unlinkSync(edit.abs);
        else fs.writeFileSync(edit.abs, edit.updated, "utf8");
        applied.push(edit);
      }
      if (options.build !== false) {
        const modules = callers.map((caller) => caller.module);
        const result = spawnSync("lake", options.buildAll ? ["build"] : ["build", ...modules], {
          cwd: REPO_ROOT,
          env: { ...process.env, LEAN_NUM_THREADS: '2' },
          encoding: "utf8",
          maxBuffer: 200 * 1024 * 1024,
        });
        buildResult = {
          ok: result.status === 0,
          status: result.status,
          output: [result.error?.message, result.stdout, result.stderr].filter(Boolean).join("\n"),
        };
        if (!buildResult.ok) throw new Error(`lake build failed; restoring the original files.\n${buildResult.output}`);
      }
    } catch (error) {
      for (const edit of applied.reverse()) {
        if (edit.original === null) {
          if (fileExists(edit.abs)) fs.unlinkSync(edit.abs);
        } else fs.writeFileSync(edit.abs, edit.original, "utf8");
      }
      throw error;
    }
    pruneEmptyParents(path.dirname(abs));
  }
  return {
    retired: true,
    dryRun: !!options.dryRun,
    from: path.relative(REPO_ROOT, abs),
    sourceModule,
    callers: callers.map((caller) => ({
      file: caller.file,
      module: caller.module,
      imports: importEntries(caller.updated).map((entry) => entry.line.trim()),
    })),
    build: buildResult,
  };
}

function renderMove(report) {
  if (!report.moved) return `move skipped: ${report.reason}`;
  const out = [
    `${report.dryRun ? "[dry-run] " : ""}moved ${report.info.name || `instance@${report.info.line}`}`,
    `  from: ${report.from}`,
    `  to:   ${report.to}${report.created ? "  (created)" : ""}`,
    `  source import: ${report.targetModule}`,
    report.build ? `  build: ${report.build.ok ? "ok" : "FAILED (" + report.build.status + ")"}` : "  build: skipped",
  ];
  if (report.retired) {
    out.push(`  ${report.dryRun ? "would retire" : "retired"} import-only source`);
    for (const caller of report.callers || []) {
      const file = typeof caller === "string" ? caller : caller.file;
      out.push(`  ${report.dryRun ? "would expand" : "expanded"} imports in ${file}`);
    }
  }
  if (report.imports) {
    out.push("  target imports:");
    if (report.imports.length === 0) out.push("    (none)");
    for (const module of report.imports) out.push(`    ${module}`);
  }
  return out.join("\n");
}

function cli() {
  const options = new Map();
  let file;
  const argv = process.argv.slice(2);
  try {
    for (let i = 0; i < argv.length; i++) {
      const arg = argv[i];
      if (arg === "--dry-run" || arg === "--no-build" || arg === "--build-all") {
        options.set(arg, true);
      } else if (arg === "--instance" || arg === "--to") {
        const value = argv[++i];
        if (!value || value.startsWith("-")) throw new Error(`${arg} requires a value`);
        options.set(arg, value);
      } else if (arg.startsWith("-") || file) {
        throw new Error(`Unexpected argument: ${arg}`);
      } else {
        file = arg;
      }
    }
    if (!file) {
      throw new Error("Usage: node scripts/instanceMove.js --instance <name|@line> [--to <Module.Path>] [--dry-run|--no-build|--build-all] <file.lean>");
    }
    const selector = options.get("--instance");
    if (!selector) {
      if (isImportOnly(fs.readFileSync(path.resolve(file), "utf8"))) {
        const retired = retireImportOnlyInstance(file, {
          dryRun: options.has("--dry-run"),
          build: !options.has("--no-build"),
          buildAll: options.has("--build-all"),
        });
        console.log(`${retired.dryRun ? "[dry-run] " : ""}retired ${retired.from}`);
        for (const caller of retired.callers) {
          console.log(`  ${caller.file}`);
          for (const line of caller.imports) console.log(`    ${line}`);
        }
        console.log(retired.build ? `  build: ${retired.build.ok ? "ok" : "FAILED (" + retired.build.status + ")"}` : "  build: skipped");
        if (!retired.build || retired.build.ok) process.exitCode = 0;
        else {
          process.exitCode = 1;
          console.error(retired.build.output.split("\n").slice(-30).join("\n"));
        }
        return;
      }
      throw new Error("instanceMove requires --instance <name|@line>");
    }
    const report = moveInstance(file, selector, {
      dryRun: options.has("--dry-run"),
      build: !options.has("--no-build"),
      buildAll: options.has("--build-all"),
      to: options.get("--to"),
    });
    console.log(renderMove(report));
    if (report.moved && (!report.build || report.build.ok)) process.exitCode = 0;
    else if (report.reason === "target equals source") process.exitCode = 0;
    else process.exitCode = 1;
    if (report.build && !report.build.ok) console.error(report.build.output.split("\n").slice(-30).join("\n"));
  } catch (error) {
    console.error(error.message || error);
    process.exitCode = 1;
  }
}

const isMain = process.argv[1] &&
  pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url;

if (isMain) cli();
