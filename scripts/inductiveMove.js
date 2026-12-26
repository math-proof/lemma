/**
 * Relocate one `inductive` declaration to its canonical path.
 *
 *   node scripts/inductiveMove.js --inductive <name|@line> \
 *     [--to <Module.Path>] [--dry-run|--no-build|--build-all] <file.lean>
 *
 * A file may contain several inductive declarations, so this moves one AST
 * declaration (plus its docstring/attributes), not the whole module. The
 * canonical dotted path `Inductive.Lean.ExprWithAttr.LeanFunctionName.…` maps to the module
 * file `Inductive/Lean/ExprWithAttr/LeanFunctionName/…/….lean`. A non-private moved
 * declaration keeps a public import bridge in the source; when the last
 * declaration leaves, the source is retired and its direct importers receive
 * its public imports. The moved block keeps its actual enclosing namespace;
 * library folders and `open` commands do not supply one, so a top-level
 * declaration stays top-level. Destination imports are compile-verified and
 * minimized with `prune_import.js`; if the initial destination does not
 * elaborate, no import is removed.
 */
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { spawnSync } from "node:child_process";
import { importEntries, minimizeImportsCompiled } from "./prune_import.js";
import { REPO_ROOT, fileExists } from "../server/lean/modulePath.js";
import { cls } from "./lemmaSection.js";
import { compileForDefPath, unwrappedCommand } from "./defPath.js";
import {
  collapseBlankRun,
  ensureImport,
  expandImportOnlyModule,
  extractDefBlock,
  insertPreambleOpens,
  isImportOnly,
  moveContext,
  normalizeModuleHeader,
  precedingDocLine,
  pruneEmptyParents,
} from "./defMove.js";
import { inductivePaths } from "./inductivePath.js";

function selectorMatches(info, selector) {
  if (!selector) return false;
  if (/^@\d+$/.test(selector)) return info.line === Number(selector.slice(1));
  return info.name === selector || info.typeName === selector || info.name?.split(".").at(-1) === selector;
}

function findInductive(abs, source, selector) {
  const report = inductivePaths(abs, { source });
  const matches = report.inductives.filter((info) => selectorMatches(info, selector));
  if (!selector && report.inductives.length === 1) matches.push(report.inductives[0]);
  if (matches.length !== 1) {
    const choices = report.inductives
      .map((info) => `${info.typeName}@${info.line}`)
      .join(", ");
    throw new Error(
      `--inductive must match exactly one declaration (matched ${matches.length}); available: ${choices}`,
    );
  }
  return { info: matches[0], report };
}

function toTargetRel(argument) {
  let value = String(argument).trim().replaceAll("\\", "/");
  if (value.endsWith(".lean")) value = value.slice(0, -5);
  if (value.includes("/")) {
    value = value.replace(/^\/+|\/+$/g, "");
    return value.startsWith("Inductive/") ? `${value}.lean` : `Inductive/${value}.lean`;
  }
  const dotted = value.replace(/^Inductive\./, "");
  return `Inductive/${dotted.replaceAll(".", "/")}.lean`;
}

function nextInductiveLine(children, index, lines) {
  for (let i = index + 1; i < children.length; i++) {
    const node = children[i];
    if (cls(node) === "LeanCaret") continue;
    const sourceLine = lines?.[node.line - 1] ?? "";
    if (/^\s*\|/.test(sourceLine) || /^\s*deriving\b/.test(sourceLine)) continue;
    return node.line;
  }
  return null;
}

function isPrivateInductive(block) {
  return /\bprivate\s+(?:(?:noncomputable|unsafe|partial)\s+)*inductive\b/.test(block);
}

/**
 * @param {string} filePath source `.lean`
 * @param {string} selector inductive name, short name, or `@<line>`
 * @param {{ dryRun?: boolean, build?: boolean, buildAll?: boolean, to?: string }} [options]
 */
export function moveInductive(filePath, selector, options = {}) {
  const abs = path.resolve(filePath);
  const source = fs.readFileSync(abs, "utf8");
  const { info } = findInductive(abs, source, selector);
  if (!info.expected && !options.to) {
    return { moved: false, reason: "could not classify a canonical path", info };
  }
  const targetRel = options.to ? toTargetRel(options.to) : info.expected;
  const targetAbs = path.join(REPO_ROOT, targetRel);
  if (path.resolve(targetAbs) === abs) {
    return { moved: false, reason: "already at canonical path", info };
  }
  if (fileExists(targetAbs)) {
    throw new Error(`${targetRel} already exists; merge that file or choose --to <Module.Path>`);
  }

  const ast = compileForDefPath(source);
  const children = ast.args || [];
  const index = children.findIndex((command) => {
    const declaration = unwrappedCommand(command);
    return cls(declaration) === "LeanInductive" && declaration.line === info.line;
  });
  if (index < 0) throw new Error(`inductive ${selector} not found at line ${info.line}`);

  const lines = source.split("\n");
  const docLine = precedingDocLine(children, index);
  const nextLine = nextInductiveLine(children, index, lines);
  const { startIdx, endIdx, block } = extractDefBlock(source, children[index].line, docLine, nextLine);
  const context = moveContext(children, index, source);
  const hoistOpens = context.topOpens.length > 0;
  const plainOpens = hoistOpens ? context.topOpens : [];
  const bodyOpens = hoistOpens ? context.scopedOpens : context.opens;
  const bodyBlock = [
    ...bodyOpens.map((open) => `${open} in`),
    block.trimEnd(),
  ].join("\n");
  const namespace = context.namespace || info.namespace;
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
  const isPrivate = isPrivateInductive(block);
  const publicBridge = sourceIsModule && !isPrivate;
  const sourceWithImport = normalizeModuleHeader(ensureImport(newSource, targetModule, publicBridge));

  let targetSource = sourceIsModule ? "module\n@[expose] public section\n" : "";
  for (const entry of importEntries(source)) {
    if (entry.module === targetModule) continue;
    if (importEntries(targetSource).some((other) =>
      other.module === entry.module && other.prefix === entry.prefix)) continue;
    const targetLines = targetSource.split("\n");
    const last = importEntries(targetSource).at(-1)?.index ??
      targetLines.findIndex((line) => /^\s*module\s*$/.test(line));
    targetLines.splice(last + 1, 0, entry.line);
    targetSource = targetLines.join("\n");
  }
  if (plainOpens.length) targetSource = insertPreambleOpens(targetSource, plainOpens);
  const initialTargetText = normalizeModuleHeader(
    (targetSource.trimEnd() + "\n\n" + trimmedBlock).trimEnd() + "\n",
  );
  const targetPrune = minimizeImportsCompiled(initialTargetText, {
    module: targetModule,
    probeName: path.basename(targetRel),
  });
  const targetText = targetPrune.source;
  const targetImports = importEntries(targetText).map((entry) => entry.module);

  const retire = !isPrivate && isImportOnly(newSource);
  const callers = retire ? expandImportOnlyModule(sourceModule, sourceWithImport) : null;
  if (retire && !callers) {
    throw new Error(`Cannot retire ${sourceModule}: an importer uses an import form that cannot be rewritten`);
  }

  let buildResult = null;
  if (!options.dryRun) {
    const edits = [
      { abs: targetAbs, original: null, updated: targetText },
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
        const result = spawnSync("lake", options.buildAll ? ["build"] : ["build", ...new Set(modules)], {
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
    removedImports: targetPrune.removed,
    pruneVerified: targetPrune.verified,
    retired: callers !== null,
    callers: callers?.map((caller) => caller.file) ?? [],
    ...(options.dryRun ? { source: sourceWithImport, target: targetText } : {}),
    build: buildResult,
  };
}

function renderMove(report) {
  if (!report.moved) return `move skipped: ${report.reason}`;
  const out = [
    `${report.dryRun ? "[dry-run] " : ""}moved ${report.info.name}`,
    `  from: ${report.from}`,
    `  to:   ${report.to}`,
    `  path: ${report.info.path}`,
    report.build
      ? `  build: ${report.build.ok ? "ok" : "FAILED (" + report.build.status + ")"}`
      : "  build: skipped",
  ];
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
      } else if (arg === "--inductive" || arg === "--to") {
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
        "Usage: node scripts/inductiveMove.js --inductive <name|@line> [--to <Module.Path>] [--dry-run|--no-build|--build-all] <file.lean>",
      );
    }
    const report = moveInductive(file, options.get("--inductive"), {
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
