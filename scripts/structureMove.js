/**
 * Relocate one `structure` declaration to its canonical path.
 *
 *   node scripts/structureMove.js --structure <name|@line> \
 *     [--to <Module.Path>] [--dry-run|--no-build|--build-all|--allow-existing-errors|--batch-baseline] <file.lean>
 *
 * A file may contain several structure declarations, so this moves one AST
 * declaration (plus its docstring/attributes) together with all of its fields
 * and `deriving` clauses, not the whole module. The canonical dotted path
 * `Structure.UnaryPrefix.Name` maps to `Structure/UnaryPrefix/Name.lean`. A non-private
 * moved declaration keeps a public import bridge in the source; when the last
 * declaration leaves, the source is retired and its direct importers receive
 * its public imports. The moved block keeps its actual enclosing namespace;
 * library folders and `open` commands do not supply one, so a top-level
 * declaration stays top-level. Destination imports are compile-verified and
 * minimized with `prune_import.js`; if the initial destination does not
 * elaborate, no import is removed. The selected build checks still run on a move.
 */
import { baselineCheck, batchBaselineCheck, applyMoveEdits } from "./moveVerification.js";
import { get_lake_path, get_lean_env } from "../server/lean/echo2vue.js";
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { spawnSync } from "node:child_process";
import { importEntries, minimizeImportsCompiled } from "./prune_import.js";
import { REPO_ROOT, fileExists } from "../server/lean/modulePath.js";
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
  pruneEmptyParents,
  withOpenProbe,
} from "./defMove.js";
import { parseStructureSource, structureLayout, structurePaths } from "./structurePath.js";

function selectorMatches(info, selector) {
  if (!selector) return false;
  if (/^@\d+$/.test(selector)) return info.line === Number(selector.slice(1));
  return info.name === selector || info.typeName === selector || info.name?.split(".").at(-1) === selector;
}

function findStructure(abs, source, selector) {
  const parsed = parseStructureSource(source);
  const report = structurePaths(abs, { source, parsed });
  const matches = report.structures.filter((info) => selectorMatches(info, selector));
  if (!selector && report.structures.length === 1) matches.push(report.structures[0]);
  if (matches.length !== 1) {
    const choices = report.structures
      .map((info) => `${info.typeName}@${info.line}`)
      .join(", ");
    throw new Error(
      `--structure must match exactly one declaration (matched ${matches.length}); available: ${choices}`,
    );
  }
  return { info: matches[0], report, parsed };
}

function toTargetRel(argument) {
  let value = String(argument).trim().replaceAll("\\", "/");
  if (value.endsWith(".lean")) value = value.slice(0, -5);
  if (value.includes("/")) {
    value = value.replace(/^\/+|\/+$/g, "");
    return value.startsWith("Structure/") ? `${value}.lean` : `Structure/${value}.lean`;
  }
  const dotted = value.replace(/^Structure\./, "");
  return `Structure/${dotted.replaceAll(".", "/")}.lean`;
}

function nextStructureLine(source, node) {
  return structureLayout(source, node).endLine + 2;
}

function isPrivateStructure(block) {
  return /\bprivate\s+(?:(?:noncomputable|unsafe|partial)\s+)*structure\b/.test(block);
}

// Attribute continuations can be separate siblings. Read their masked source
// lines, since the parser can reprint a qualified name with a space.
export function activeInstanceNames(children, index, masked) {
  const lines = masked.split("\n");
  const scopes = [[]];
  const active = [];
  for (const node of children.slice(0, index)) {
    const kind = cls(node);
    if (kind === "LeanNamespace" || kind === "LeanSection") scopes.push([]);
    if (kind === "LeanEnd" && scopes.length > 1) {
      for (const entry of scopes.pop()) entry.expired = true;
    }
    if (kind !== "LeanAttribute" || node.localCommand) continue;
    const line = lines[node.line - 1];
    const match = /^\s*attribute\s*\[\s*(local\s+)?instance\s*\]\s*(.*)$/.exec(line);
    if (!match) continue;
    let names = match[2];
    for (let i = node.line; i < children[index].line - 1 &&
        lines[i].search(/\S/) > line.search(/\S/); i++) names += " " + lines[i].trim();
    const parts = names.trim().split(/\s+/);
    if (parts.includes("in") || !parts.every(s => /^[\p{L}\p{N}_'.!?]+$/u.test(s))) continue;
    const entry = { parts };
    active.push(entry);
    if (match[1]) scopes.at(-1).push(entry);
  }
  return active.filter(e => !e.expired).flatMap(e => e.parts);
}

// Local replay avoids exporting registrations or removing them from the
// original module. Keep an instance if omitting it changes elaboration.
function requiredInstances(names, render) {
  if (!names.length) return [];
  const dir = fs.mkdtempSync(path.join(REPO_ROOT, "tmp", "structureInstances"));
  const probe = path.join(dir, "Probe.lean");
  const fingerprint = entries => {
    fs.writeFileSync(probe, withOpenProbe(render(entries)));
    const result = spawnSync(get_lake_path(), ["env", "lean", "-j", "2", probe], {
      cwd: REPO_ROOT, encoding: "utf8", maxBuffer: 200 * 1024 * 1024,
      env: { ...get_lean_env(REPO_ROOT), LEAN_NUM_THREADS: "2" },
    });
    if (result.error || result.signal) throw result.error ?? Error("Interrupted: " + result.signal);
    if (result.status !== 0) return null;
    return result.stdout.split("\n").filter(s => s.startsWith("DEF_PATH_OPEN ")).sort().join("\n") || null;
  };
  try {
    const original = fingerprint(names);
    if (!original) throw Error("Cannot verify instance registrations for the moved structure");
    if (fingerprint([]) === original) return [];
    let kept = names;
    for (let i = names.length - 1; i >= 0 && kept.length > 1; i--) {
      const trial = kept.filter((_, j) => i !== j);
      if (fingerprint(trial) === original) kept = trial;
    }
    return kept;
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

/**
 * @param {string} filePath source `.lean`
 * @param {string} selector structure name, short name, or `@<line>`
 * @param {{ dryRun?: boolean, build?: boolean, buildAll?: boolean, to?: string }} [options]
 */
export function moveStructure(filePath, selector, options = {}) {
  const baseline = options.batchBaseline ? batchBaselineCheck : options.allowExistingErrors ? baselineCheck : null;
  if (baseline && (options.build === false || options.buildAll))
    throw Error("Baseline verification requires targeted builds");
  const abs = path.resolve(filePath);
  const source = fs.readFileSync(abs, "utf8");
  const { info, parsed, report } = findStructure(abs, source, selector);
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

  const { ast, masked, docs } = parsed;
  const children = ast.args || [];
  const index = children.findIndex((command) => {
    const declaration = unwrappedCommand(command);
    return cls(declaration) === "LeanStructure" && declaration.line === info.line;
  });
  if (index < 0) throw new Error(`structure ${selector} not found at line ${info.line}`);

  const lines = source.split("\n");
  const firstLine = parsed.optionStarts.get(info.line) ?? children[index].line;
  const offset = lines.slice(0, firstLine - 1).reduce((n, l) => n + l.length + 1, 0);
  const doc = docs.findLast(d => d.end + 2 <= offset);
  const docLine = doc && source[doc.start - 1] === "-" && !masked.slice(doc.end + 2, offset).trim()
    ? source.slice(0, doc.start - 3).split("\n").length : null;
  const nextLine = nextStructureLine(masked, children[index]);
  const { startIdx, endIdx, block } = extractDefBlock(source, firstLine, docLine, nextLine);
  const context = moveContext(children, index, source);
  const hoistOpens = context.topOpens.length > 0;
  const plainOpens = hoistOpens ? context.topOpens : [];
  const bodyOpens = hoistOpens ? context.scopedOpens : context.opens;
  const groups = context.variableScopes;
  const renderBlock = names => {
    const bodyBlock = [
      ...context.universes,
      ...bodyOpens,
      ...names.map(name => "attribute [local instance] " + name),
      ...groups.flatMap((group, i) => i ? ["section", ...group] : group),
      block.trimEnd(),
      ...groups.slice(1).map(() => "end"),
    ].join("\n");
    const namespace = context.namespace || info.namespace;
    return namespace
      ? [`namespace ${namespace}`, "", bodyBlock, "", `end ${namespace}`].join("\n")
      : bodyBlock;
  };

  const newSource = collapseBlankRun(
    [...lines.slice(0, startIdx), ...lines.slice(endIdx)],
    startIdx,
  ).join("\n");

  const targetModule = targetRel.replace(/\.lean$/, "").replaceAll("/", ".");
  const sourceModule = path.relative(REPO_ROOT, abs).replace(/\.lean$/, "").replaceAll(path.sep, ".");
  const sourceIsModule = /^\s*module\s*$/m.test(source);
  const isPrivate = isPrivateStructure(block);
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
  // Keep upstream notices on either side of the module command. Use the
  // original text so nested license blocks and links survive retirement.
  const maskedLines = masked.split("\n");
  const header = [];
  for (let i = 0; i < startIdx; i++) {
    const command = maskedLines[i].trim();
    if (command === "module") continue;
    if (command) break;
    header.push(lines[i]);
  }
  const notices = header.join("\n").trimEnd();
  const renderTarget = names => (notices ? notices + "\n\n" : "") + normalizeModuleHeader(
    (targetSource.trimEnd() + "\n\n" + renderBlock(names)).trimEnd() + "\n",
  );
  const instances = requiredInstances(activeInstanceNames(children, index, masked), renderTarget);
  const trimmedBlock = renderBlock(instances);
  const initialTargetText = renderTarget(instances);
  const targetPrune = minimizeImportsCompiled(initialTargetText, { module: targetModule });
  const targetText = targetPrune.source;
  const targetImports = importEntries(targetText).map((entry) => entry.module);

  const retire = !isPrivate && report.structures.length === 1 &&
    isImportOnly(newSource, text => parseStructureSource(text).ast);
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
      if (!fileExists(targetAbs)) pruneEmptyParents(path.dirname(targetAbs));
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
      if (arg === "--dry-run" || arg === "--no-build" || arg === "--build-all" || arg === "--allow-existing-errors" || arg === "--batch-baseline") {
        options.set(arg, true);
      } else if (arg === "--structure" || arg === "--to") {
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
        "Usage: node scripts/structureMove.js --structure <name|@line> [--to <Module.Path>] [--dry-run|--no-build|--build-all|--allow-existing-errors|--batch-baseline] <file.lean>",
      );
    }
    const report = moveStructure(file, options.get("--structure"), {
      dryRun: options.has("--dry-run"),
      build: !options.has("--no-build"),
      batchBaseline: options.has("--batch-baseline"),
      allowExistingErrors: options.has("--allow-existing-errors"),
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
