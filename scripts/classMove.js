/**
 * Relocate one `class` declaration to its canonical path.
 *
 *   node scripts/classMove.js --class <name|@line> \
 *     [--to <Module.Path>] [--dry-run|--no-build|--build-all|--allow-existing-errors|--batch-baseline] [--compact-imports] <file.lean>
 *
 * --allow-existing-errors builds the original first and permits only
 * matching pre-existing direct caller failures. Targets must build cleanly.
 * A file may contain several class declarations, so this moves one AST
 * declaration (plus its docstring/attributes), not the whole module. The
 * canonical dotted path `Class.Vector.Dot.Type.Type.OutParamType` maps to the
 * module file `Class/Vector/Dot/Type/Type/OutParamType.lean`. A non-private
 * moved declaration keeps a public import bridge in the source; when the last
 * declaration leaves, the source is retired and its direct importers receive
 * its public imports. An explicit enclosing namespace is preserved around the
 * moved block; a top-level declaration stays top-level with no namespace
 * prefix on its target path.
 */
import { baselineCheck, batchBaselineCheck, applyMoveEdits } from "./moveVerification.js";
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { spawnSync } from "node:child_process";
import { importEntries, minimizeImportsCompiled } from "./prune_import.js";
import { REPO_ROOT, fileExists } from "../server/lean/modulePath.js";
import { get_lake_path, get_lean_env } from "../server/lean/echo2vue.js";
import { cls } from "./lemmaSection.js";
import { unwrappedCommand } from "./defPath.js";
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
import { classPaths, compileForClassPath } from "./classPath.js";

// Compact only a public bridge whose entire surface is explicitly re-exported.
export function reexportsImports(source, target) {
  const exported = new Set(importEntries(target).filter(e => e.prefix === "public import").map(e => e.module));
  return importEntries(source).every(e => e.prefix === "public import" && exported.has(e.module));
}

function selectorMatches(info, selector) {
  if (!selector) return false;
  if (/^@\d+$/.test(selector)) return info.line === Number(selector.slice(1));
  return info.name === selector || info.typeName === selector ||
    info.name?.split(".").at(-1) === selector;
}

function findClass(abs, source, selector) {
  const report = classPaths(abs, { source });
  const matches = report.classes.filter((info) => selectorMatches(info, selector));
  if (!selector && report.classes.length === 1) matches.push(report.classes[0]);
  if (matches.length !== 1) {
    const choices = report.classes
      .map((info) => `${info.typeName}@${info.line}`)
      .join(", ");
    throw new Error(
      `--class must match exactly one declaration (matched ${matches.length}); available: ${choices}`,
    );
  }
  return { info: matches[0], report };
}

function toTargetRel(argument) {
  let value = String(argument).trim().replaceAll("\\", "/");
  if (value.endsWith(".lean")) value = value.slice(0, -5);
  if (value.includes("/")) {
    value = value.replace(/^\/+|\/+$/g, "");
    return value.startsWith("Class/") ? `${value}.lean` : `Class/${value}.lean`;
  }
  const dotted = value.replace(/^Class\./, "");
  return `Class/${dotted.replaceAll(".", "/")}.lean`;
}

function nextClassLine(children, index, lines) {
  // The parser can emit later fields as siblings of the class. Their
  // indentation still places them inside the declaration's layout block.
  const classLine = unwrappedCommand(children[index]).line;
  const indent = lines[classLine - 1].search(/\S/);
  for (let i = index + 1; i < children.length; i++) {
    const node = children[i];
    if (cls(node) === "LeanCaret") continue;
    const sourceLine = lines[node.line - 1] ?? "";
    if (node.line <= classLine || sourceLine.search(/\S/) > indent) continue;
    if (/^\s*\|/.test(sourceLine) || /^\s*deriving\b/.test(sourceLine)) continue;
    return node.line;
  }
  return null;
}

function isPrivateClass(block) {
  return /\bprivate\s+(?:(?:noncomputable|unsafe|partial|protected)\s+)*class\b/.test(block);
}

/**
 * @param {string} filePath source `.lean`
 * @param {string} selector class name, short name, or `@<line>`
 * @param {{ dryRun?: boolean, build?: boolean, buildAll?: boolean, to?: string }} [options]
 */
export function moveClass(filePath, selector, options = {}) {
  const baseline = options.batchBaseline ? batchBaselineCheck : options.allowExistingErrors ? baselineCheck : null;
  if (baseline && (options.build === false || options.buildAll))
    throw Error("--allow-existing-errors requires targeted builds");
  const abs = path.resolve(filePath);
  const source = fs.readFileSync(abs, "utf8");
  const { info } = findClass(abs, source, selector);
  if (!info.expected && !options.to) {
    return { moved: false, reason: "could not classify a canonical path", info };
  }
  const targetRel = options.to ? toTargetRel(options.to) : info.expected;
  const targetAbs = path.join(REPO_ROOT, targetRel);
  if (path.resolve(targetAbs) === abs) {
    return { moved: false, reason: "already at canonical path", info };
  }
  const targetExists = fileExists(targetAbs);

  const ast = compileForClassPath(source);
  const children = ast.args || [];
  const index = children.findIndex((command) => {
    const declaration = unwrappedCommand(command);
    return cls(declaration) === "LeanClass" && declaration.line === info.line;
  });
  if (index < 0) throw new Error(`class ${selector} not found at line ${info.line}`);

  const lines = source.split("\n");
  let docLine = precedingDocLine(children, index);
  // The parser can leave a single-command variable scope as a sibling.
  // Remove it from the source together with the declaration it controls.
  let start = (docLine ?? children[index].line) - 1;
  while (start > 0 && /^\s*variable\b.*\bin\s*$/.test(lines[start - 1])) docLine = start--;
  const nextLine = nextClassLine(children, index, lines);
  const { startIdx, endIdx, block } = extractDefBlock(source, children[index].line, docLine, nextLine);
  let duplicate = false;
  if (targetExists) {
    const existingTarget = fs.readFileSync(targetAbs, "utf8");
    const { classes: targetClasses } = classPaths(targetAbs, { source: existingTarget });
    const targetInfo = targetClasses.find((entry) => entry.path === info.path);
    if (!targetInfo) {
      throw new Error(`${targetRel} already exists; merge that file or choose --to <Module.Path>`);
    }
    const targetAst = compileForClassPath(existingTarget);
    const targetChildren = targetAst.args || [];
    const targetIndex = targetChildren.findIndex((command) => {
      const declaration = unwrappedCommand(command);
      return cls(declaration) === "LeanClass" && declaration.line === targetInfo.line;
    });
    if (targetIndex < 0) throw new Error(`${targetRel} does not contain class ${info.name}`);
    const targetLines = existingTarget.split("\n");
    const targetDocLine = precedingDocLine(targetChildren, targetIndex);
    const targetNextLine = nextClassLine(targetChildren, targetIndex, targetLines);
    const targetBlock = extractDefBlock(
      existingTarget,
      targetChildren[targetIndex].line,
      targetDocLine,
      targetNextLine,
    ).block;
    const normalize = (value) => value.trim().replace(/\s+/g, " ");
    if (normalize(block) !== normalize(targetBlock)) {
      throw new Error(
        `${targetRel} already exists with a different class ${info.name}; merge it manually`,
      );
    }
    duplicate = true;
  }
  const context = moveContext(children, index, source);
  const hoistOpens = context.topOpens.length > 0;
  const plainOpens = hoistOpens ? context.topOpens : [];
  const bodyOpens = hoistOpens ? context.scopedOpens : context.opens;
  // Preserve shadowing when nested sections redeclare a binder.
  const groups = context.variableScopes;
  const bodyBlock = [
    ...context.universes,
    ...bodyOpens,
    ...groups.flatMap((group, i) => i ? ["section", ...group] : group),
    block.trimEnd(),
    ...groups.slice(1).map(() => "end"),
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
  const isPrivate = isPrivateClass(block);
  const publicBridge = sourceIsModule && !isPrivate;
  const sourceWithImport = normalizeModuleHeader(ensureImport(newSource, targetModule, publicBridge));

  let targetText = null;
  let targetImports = [];
  if (!duplicate) {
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
    const initialTarget = normalizeModuleHeader(
      (targetSource.trimEnd() + "\n\n" + trimmedBlock).trimEnd() + "\n",
    );
    targetText = minimizeImportsCompiled(initialTarget, { module: targetModule }).source;
    targetImports = importEntries(targetText).map((entry) => entry.module);
  }

  const retire = !isPrivate && isImportOnly(newSource, compileForClassPath);
  const compact = !!(options.compactImports && retire && publicBridge && !duplicate &&
    reexportsImports(source, targetText));
  const bridge = compact ? `module\npublic import ${targetModule}\n` : sourceWithImport;
  const callers = retire ? expandImportOnlyModule(sourceModule, bridge) : null;
  if (retire && !callers) {
    throw new Error(`Cannot retire ${sourceModule}: an importer uses an import form that cannot be rewritten`);
  }

  let buildResult = null;
  if (!options.dryRun) {
    const edits = [
      ...(duplicate ? [] : [{ abs: targetAbs, original: null, updated: targetText }]),
      ...(callers ?? []),
      { abs, original: source, updated: callers ? null : sourceWithImport },
    ];
    const direct = baseline
      ? callers ?? expandImportOnlyModule(sourceModule, source)?.map(e => ({ ...e, updated: e.original }))
      : [];
    if (!direct) throw Error("Cannot safely enumerate direct importers");
    const check = baseline?.(sourceModule, direct);
    try {
      applyMoveEdits(edits, () => {
        if (check) {
          check(callers ? [targetModule] : [targetModule, sourceModule]);
          buildResult = { ok: true, status: 0, output: "", baseline: true };
          return;
        }
        if (options.build !== false) {
          const modules = [
            targetModule,
            ...(callers ? callers.map((caller) => caller.module) : [sourceModule]),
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
      });
    } catch (error) {
      if (!duplicate && !fileExists(targetAbs)) pruneEmptyParents(path.dirname(targetAbs));
      throw error;
    }
    if (callers) pruneEmptyParents(path.dirname(abs));
  }

  return {
    moved: true,
    duplicate,
    dryRun: !!options.dryRun,
    info,
    from: path.relative(REPO_ROOT, abs),
    to: targetRel,
    block: trimmedBlock,
    imports: targetImports,
    compact,
    retired: callers !== null,
    callers: callers?.map((caller) => caller.file) ?? [],
    ...(options.dryRun ? { source: sourceWithImport, ...(duplicate ? {} : { target: targetText }) } : {}),
    build: buildResult,
  };
}

function renderMove(report) {
  if (!report.moved) return `move skipped: ${report.reason}`;
  const out = [
    `${report.dryRun ? "[dry-run] " : ""}${report.duplicate ? "removed duplicate" : "moved"} ${report.info.name}`,
    `  from: ${report.from}`,
    `  to:   ${report.to}`,
    `  path: ${report.info.path}`,
    report.build
      ? report.build.baseline ? "  build: baseline check passed" : `  build: ${report.build.ok ? "ok" : "FAILED (" + report.build.status + ")"}`
      : "  build: skipped",
  ];
  if (report.compact) out.push("  compact imports via " + report.to.replace(/\.lean$/, "").replaceAll("/", "."));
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
      if (arg === "--dry-run" || arg === "--no-build" || arg === "--build-all" || arg === "--allow-existing-errors" || arg === "--batch-baseline" || arg === "--compact-imports") {
        options.set(arg, true);
      } else if (arg === "--class" || arg === "--to") {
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
        "Usage: node scripts/classMove.js --class <name|@line> [--to <Module.Path>] [--dry-run|--no-build|--build-all|--allow-existing-errors|--batch-baseline] [--compact-imports] <file.lean>",
      );
    }
    const report = moveClass(file, options.get("--class"), {
      dryRun: options.has("--dry-run"),
      build: !options.has("--no-build"),
      allowExistingErrors: options.has("--allow-existing-errors"),
      compactImports: options.has("--compact-imports"),
      batchBaseline: options.has("--batch-baseline"),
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
