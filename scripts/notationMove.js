/**
 * Relocate one notation-family declaration to its canonical path.
 *
 *   node scripts/notationMove.js --notation <name|@line> \
 *     [--to <Module.Path>] [--dry-run|--no-build|--build-all] <file.lean>
 *
 * A file may contain several notation-family declarations, so this moves one
 * AST declaration (plus its docstring/attributes), not the whole module. The
 * canonical target is `Notation/<Kind>/<Target>.lean` from `notationPath.js`.
 * If the source keeps declarations, the target publicly imports the source so
 * RHS names such as `Dot.dot` remain resolvable. When the last declaration
 * leaves, the source is retired and its direct importers receive its public
 * imports, including the new target.
 */
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { spawnSync } from "node:child_process";
import { importEntries, minimizeImportsCompiled } from "./prune_import.js";
import { REPO_ROOT, fileExists } from "../server/lean/modulePath.js";
import { get_lake_path, get_lean_env } from "../server/lean/echo2vue.js";
import { cls } from "./lemmaSection.js";
import { compileForDefPath, unwrappedCommand } from "./defPath.js";
import {
  collapseBlankRun,
  ensureImport,
  expandImportOnlyModule,
  extractDefBlock,
  insertIntoNamespaceBody,
  insertPreambleOpens,
  isImportOnly,
  moduleDependsOn,
  moveContext,
  namespaceEndLine,
  normalizeModuleHeader,
  precedingDocLine,
  pruneEmptyParents,
  nextSiblingLine,
} from "./defMove.js";
import { notationPaths } from "./notationPath.js";

const NOTATION_KINDS = new Set([
  "LeanNotation",
  "LeanInfixr",
  "LeanInfixl",
  "LeanInfix",
  "LeanPrefix",
  "LeanPostfix",
]);

function notationLabel(info) {
  return info.name || `${info.keyword}:${info.target || "?"}`;
}

function selectorMatches(info, selector) {
  if (!selector) return false;
  if (/^@\d+$/.test(selector)) return info.line === Number(selector.slice(1));
  const label = notationLabel(info);
  return info.name === selector || info.target === selector ||
    info.keyword === selector || info.kind === selector ||
    info.path === selector || info.expected === selector ||
    label === selector || `${label}@${info.line}` === selector;
}

function findNotation(abs, source, selector) {
  const report = notationPaths(abs, { source });
  const matches = report.notations.filter((info) => selectorMatches(info, selector));
  if (!selector && report.notations.length === 1) matches.push(report.notations[0]);
  if (matches.length !== 1) {
    const choices = report.notations
      .map((info) => `${notationLabel(info)}@${info.line}`)
      .join(", ");
    throw new Error(
      `--notation must match exactly one declaration (matched ${matches.length}); available: ${choices}`,
    );
  }
  return { info: matches[0], report };
}

function toTargetRel(argument) {
  let value = String(argument).trim().replaceAll("\\", "/");
  if (value.endsWith(".lean")) value = value.slice(0, -5);
  if (value.includes("/")) {
    value = value.replace(/^\/+|\/+$/g, "");
    return value.startsWith("Notation/") ? `${value}.lean` : `Notation/${value}.lean`;
  }
  const dotted = value.replace(/^Notation\./, "");
  return `Notation/${dotted.replaceAll(".", "/")}.lean`;
}

function isPrivateNotation(block) {
  return /\bprivate\s+(?:(?:noncomputable|unsafe|partial|protected)\s+)*(?:notation\d*|infixr|infixl|infix|prefix|postfix)\b/.test(block);
}

function insertImport(targetSource, entry) {
  if (importEntries(targetSource).some((other) =>
    other.module === entry.module && other.prefix === entry.prefix)) return targetSource;
  const lines = targetSource.split("\n");
  const last = importEntries(targetSource).at(-1)?.index ??
    lines.findIndex((line) => /^\s*module\s*$/.test(line));
  lines.splice(last + 1, 0, entry.line);
  return lines.join("\n");
}

/** Direct importers of `sourceModule` need `targetModule` to keep the notation
 *  visible when the source keeps declarations and cannot re-export the target.
 *  Since the target publicly imports the source, the target import replaces the
 *  old source import instead of being added alongside it. */
export function notationCallerEdits(sourceModule, targetModule, skipAbs = []) {
  const result = spawnSync("git", [
    "grep", "--untracked", "-l", "-z", "-F", "-e", sourceModule,
    "--", "*.lean", ":(exclude)*.echo.lean",
  ], { cwd: REPO_ROOT, encoding: "utf8", maxBuffer: 20 * 1024 * 1024 });
  if (result.error || ![0, 1].includes(result.status)) {
    throw new Error(`Could not find importers of ${sourceModule}: ${result.error?.message || result.stderr}`);
  }
  const skip = new Set([
    path.join(REPO_ROOT, sourceModule.replaceAll(".", "/") + ".lean"),
    path.join(REPO_ROOT, targetModule.replaceAll(".", "/") + ".lean"),
    ...skipAbs,
  ].map((abs) => path.resolve(abs)));
  const callers = [];
  for (const file of result.stdout.split("\0").filter(Boolean)) {
    const abs = path.join(REPO_ROOT, file);
    if (skip.has(path.resolve(abs)) || fs.lstatSync(abs).isSymbolicLink()) continue;
    const original = fs.readFileSync(abs, "utf8");
    const allEntries = importEntries(original);
    const entries = allEntries.filter((entry) =>
      entry.module === sourceModule && !entry.prefix.includes("meta"));
    if (!entries.length) continue;
    const callerIsModule = /^\s*module\s*$/m.test(original);
    const desiredPublic = callerIsModule && entries.some((entry) => entry.prefix.includes("public"));
    const hasTarget = allEntries.some((entry) =>
      entry.module === targetModule && !entry.prefix.includes("meta"));
    let updated;
    if (hasTarget) {
      const byIndex = new Set(entries.map((entry) => entry.index));
      const kept = original.split("\n")
        .filter((_, index) => !byIndex.has(index))
        .join("\n");
      updated = ensureImport(kept, targetModule, desiredPublic);
    } else {
      const template = (desiredPublic
        ? entries.find((entry) => entry.prefix.includes("public"))
        : null) ?? entries[0];
      const at = template.line.indexOf(sourceModule);
      const replacement = at >= 0
        ? template.line.slice(0, at) + targetModule + template.line.slice(at + sourceModule.length)
        : `${template.prefix} ${targetModule}`;
      const firstIndex = Math.min(...entries.map((entry) => entry.index));
      const byIndex = new Set(entries.map((entry) => entry.index));
      updated = original.split("\n").flatMap((line, index) => {
        if (index === firstIndex) return [replacement];
        return byIndex.has(index) ? [] : [line];
      }).join("\n");
    }
    if (updated === original) continue;
    callers.push({
      abs,
      file,
      original,
      updated,
      module: file.slice(0, -5).replaceAll("/", "."),
    });
  }
  return callers;
}

export function adjustNotationCallers(sourceModule, targetModule, options = {}) {
  const edits = notationCallerEdits(sourceModule, targetModule, options.skipAbs ?? []);
  if (!options.dryRun) {
    for (const edit of edits) fs.writeFileSync(edit.abs, edit.updated, "utf8");
  }
  return {
    callers: edits.map((edit) => edit.file),
    ...(options.dryRun ? { edits } : {}),
  };
}

/**
 * @param {string} filePath source `.lean`
 * @param {string} selector notation name, target, keyword, or `@<line>`
 * @param {{ dryRun?: boolean, build?: boolean, buildAll?: boolean, to?: string }} [options]
 */
export function moveNotation(filePath, selector, options = {}) {
  const abs = path.resolve(filePath);
  const source = fs.readFileSync(abs, "utf8");
  const { info } = findNotation(abs, source, selector);
  if (!info.expected && !options.to) {
    return { moved: false, reason: "could not classify a canonical path", info };
  }
  const targetRel = options.to ? toTargetRel(options.to) : info.expected;
  const targetAbs = path.join(REPO_ROOT, targetRel);
  if (path.resolve(targetAbs) === abs) {
    return { moved: false, reason: "already at canonical path", info };
  }

  const ast = compileForDefPath(source);
  const children = ast.args || [];
  const index = children.findIndex((command) => {
    const declaration = unwrappedCommand(command);
    return NOTATION_KINDS.has(cls(declaration)) && declaration.line === info.line;
  });
  if (index < 0) throw new Error(`notation ${selector} not found at line ${info.line}`);

  const lines = source.split("\n");
  const docLine = precedingDocLine(children, index);
  const nextLine = nextSiblingLine(children, index, lines);
  const { startIdx, endIdx, block } = extractDefBlock(source, children[index].line, docLine, nextLine);

  const existingTarget = fileExists(targetAbs) ? fs.readFileSync(targetAbs, "utf8") : null;
  const targetHasDeclarations = existingTarget != null && !isImportOnly(existingTarget);
  const context = moveContext(children, index, source);
  const hoistOpens = !targetHasDeclarations && context.topOpens.length > 0;
  const plainOpens = hoistOpens ? context.topOpens : [];
  const bodyOpens = hoistOpens ? context.scopedOpens : context.opens;
  const bodyBlock = [
    ...bodyOpens.map((open) => `${open} in`),
    block.trimEnd(),
  ].join("\n");
  const namespace = context.namespace;
  const trimmedBlock = namespace
    ? [`namespace ${namespace}`, "", bodyBlock, "", `end ${namespace}`].join("\n")
    : bodyBlock;

  const newSource = collapseBlankRun(
    [...lines.slice(0, startIdx), ...lines.slice(endIdx)],
    startIdx,
  ).join("\n");

  const targetModule = targetRel.replace(/\.lean$/, "").replaceAll("/", ".");
  const sourceModule = path.relative(REPO_ROOT, abs).replace(/\.lean$/, "").replaceAll(path.sep, ".");
  const sourceIsModule = /^\s*module\s*$/m.test(source);
  const targetIsModule = existingTarget != null
    ? /^\s*module\s*$/m.test(existingTarget)
    : sourceIsModule;
  const isPrivate = isPrivateNotation(block);
  const publicBridge = sourceIsModule && !isPrivate;
  const retire = !isPrivate && isImportOnly(newSource);
  if (!retire && sourceIsModule && moduleDependsOn(sourceModule, targetModule)) {
    throw new Error(
      `Cannot move notation from ${sourceModule} to ${targetModule}: ` +
      `the source already depends on the target, so importing the source from the target would create a cycle`,
    );
  }
  const sourceWithImport = retire
    ? normalizeModuleHeader(ensureImport(newSource, targetModule, publicBridge))
    : normalizeModuleHeader(newSource);
  const sourceRemains = !retire;

  let targetSource = existingTarget ?? (sourceIsModule ? "module\n@[expose] public section\n" : "");
  for (const entry of importEntries(source)) {
    if (entry.module === targetModule) continue;
    if (moduleDependsOn(entry.module, targetModule)) continue;
    targetSource = insertImport(targetSource, entry);
  }
  if (sourceRemains) {
    targetSource = ensureImport(targetSource, sourceModule, targetIsModule);
  }
  if (plainOpens.length) targetSource = insertPreambleOpens(targetSource, plainOpens);
  const namespaceEnd = existingTarget && namespace
    ? namespaceEndLine(targetSource, namespace)
    : null;
  const merged = namespaceEnd
    ? insertIntoNamespaceBody(targetSource, namespaceEnd, bodyBlock)
    : targetSource.trimEnd() + "\n\n" + trimmedBlock;
  // Redirected callers still need the source's remaining declarations.
  const targetText = minimizeImportsCompiled(normalizeModuleHeader(merged.trimEnd() + "\n"), {
    module: targetModule,
    keep: entry => sourceRemains && entry.module === sourceModule,
  }).source;
  const targetImports = importEntries(targetText).map((entry) => entry.module);

  let callers = null;
  if (retire) {
    callers = expandImportOnlyModule(sourceModule, sourceWithImport);
    if (!callers) {
      throw new Error(`Cannot retire ${sourceModule}: an importer uses an import form that cannot be rewritten`);
    }
  }
  const adjustedCallers = sourceRemains
    ? notationCallerEdits(sourceModule, targetModule, [abs, targetAbs])
    : [];

  let buildResult = null;
  if (!options.dryRun) {
    const edits = [
      { abs: targetAbs, original: existingTarget, updated: targetText },
      ...(callers ?? []),
      ...adjustedCallers,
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
          ...adjustedCallers.map((caller) => caller.module),
        ];
        const result = spawnSync(get_lake_path(), options.buildAll ? ["build"] : ["build", ...new Set(modules)], {
          cwd: REPO_ROOT,
          env: { ...get_lean_env(REPO_ROOT), LEAN_NUM_THREADS: '2' },
          encoding: "utf8",
          maxBuffer: 200 * 1024 * 1024,
        });
        buildResult = {
          ok: result.status === 0,
          status: result.status,
          output: [result.error?.message, result.stdout, result.stderr].filter(Boolean).join("\n"),
        };
        if (!buildResult.ok) {
          throw new Error(`lake build failed; restoring the original files.\n${buildResult.output}`);
        }
      }
    } catch (error) {
      for (const edit of applied.reverse()) {
        if (edit.original === null) {
          if (fileExists(edit.abs)) fs.unlinkSync(edit.abs);
        } else {
          fs.writeFileSync(edit.abs, edit.original, "utf8");
        }
      }
      if (applied.some((edit) => edit.abs === targetAbs && edit.original === null)) {
        pruneEmptyParents(path.dirname(targetAbs));
      }
      throw error;
    }
    if (callers) pruneEmptyParents(path.dirname(abs));
  }

  return {
    moved: true,
    dryRun: !!options.dryRun,
    info,
    from: path.relative(REPO_ROOT, abs),
    to: targetRel,
    block: trimmedBlock,
    imports: targetImports,
    sourceImport: sourceRemains ? sourceModule : null,
    retired: callers !== null,
    callers: callers?.map((caller) => caller.file) ?? [],
    adjustedCallers: adjustedCallers.map((caller) => caller.file),
    ...(options.dryRun ? { source: sourceWithImport, target: targetText } : {}),
    build: buildResult,
  };
}

function renderMove(report) {
  if (!report.moved) return `move skipped: ${report.reason}`;
  const out = [
    `${report.dryRun ? "[dry-run] " : ""}moved ${notationLabel(report.info)}`,
    `  from: ${report.from}`,
    `  to:   ${report.to}`,
    `  path: ${report.info.path}`,
    report.sourceImport ? `  target imports: ${report.sourceImport}` : null,
    report.build
      ? `  build: ${report.build.ok ? "ok" : "FAILED (" + report.build.status + ")"}`
      : "  build: skipped",
  ].filter(Boolean);
  if (report.adjustedCallers?.length) {
    out.push(`  ${report.dryRun ? "would add" : "added"} target import to direct callers:`);
    for (const caller of report.adjustedCallers) {
      out.push(`  ${report.dryRun ? "would adjust" : "adjusted"} ${caller}`);
    }
  }
  if (report.retired) {
    out.push(`  ${report.dryRun ? "would retire" : "retired"} import-only source`);
    for (const caller of report.callers) {
      out.push(`  ${report.dryRun ? "would expand" : "expanded"} imports in ${caller}`);
    }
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
      } else if (arg === "--notation" || arg === "--to") {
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
      throw new Error(
        "Usage: node scripts/notationMove.js --notation <name|@line> [--to <Module.Path>] [--dry-run|--no-build|--build-all] <file.lean>",
      );
    }
    const report = moveNotation(file, options.get("--notation"), {
      dryRun: options.has("--dry-run"),
      build: !options.has("--no-build"),
      buildAll: options.has("--build-all"),
      to: options.get("--to"),
    });
    console.log(renderMove(report));
    const benignSkip =
      report.reason === "already at canonical path" || report.reason === "target equals source";
    if (report.moved && (!report.build || report.build.ok)) process.exitCode = 0;
    else if (benignSkip) process.exitCode = 0;
    else process.exitCode = 1;
    if (report.build && !report.build.ok) {
      console.error(report.build.output.split("\n").slice(-30).join("\n"));
    }
  } catch (e) {
    console.error(e.message || e);
    process.exitCode = 1;
  }
}

const isMain =
  process.argv[1] &&
  pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url;

if (isMain) cli();
