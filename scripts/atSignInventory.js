#!/usr/bin/env node
// Read-only inventory/audit for `@` segments in Lean destination paths.
//
// Two distinct sets are reported:
//   1. committed  - paths actually tracked by git (HEAD/index) that contain `@`;
//   2. proposed   - canonical destinations `scripts/defPath.js` would emit from
//                   the current Lean sources (skipLean AST sweep, no `lake`).
//
// This tool never edits, moves or renames any file. `--from <scan.json>` renders
// a saved sweep report (for example a pre-fix baseline) as Markdown.
//
// Usage:
//   node scripts/atSignInventory.js [--json] [--check]
//       [--roots=Def,...] [--part-only]
//   node scripts/atSignInventory.js --from <scan.json> --markdown [--out <file.md>]

import fs from "node:fs";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { fileURLToPath, pathToFileURL } from "node:url";
import { defPaths } from "./defPath.js";

const SCRIPT_DIR = path.dirname(fileURLToPath(import.meta.url));
export const REPO_ROOT = path.resolve(SCRIPT_DIR, "..");

/**
 * Return the offending `/`-separated segments of a proposed destination:
 * any segment containing a raw `@` or a non-ASCII character. This is the same
 * predicate as the queue-wide regression sweep.
 * @param {string} destination Proposed `.lean` path.
 * @returns {string[]} Bad segments in path order.
 */
export function segmentViolations(destination) {
  const text = String(destination ?? "");
  const stem = text.endsWith(".lean") ? text.slice(0, -".lean".length) : text;
  return stem.split("/")
    .filter((segment) => segment.includes("@") || /[^\x00-\x7F]/.test(segment));
}

/** List all git-tracked files (NUL-delimited, safe for unusual names). */
export function listTrackedFiles(repoRoot = REPO_ROOT) {
  const out = execFileSync("git", ["ls-files", "-z"], {
    cwd: repoRoot,
    encoding: "utf8",
    maxBuffer: 256 * 1024 * 1024,
  });
  return out.split("\0").filter(Boolean);
}

/** Current short HEAD commit, or `unknown` outside a git work tree. */
export function currentCommit(repoRoot = REPO_ROOT) {
  try {
    return execFileSync("git", ["rev-parse", "--short", "HEAD"], {
      cwd: repoRoot,
      encoding: "utf8",
    }).trim();
  } catch {
    return "unknown";
  }
}

/**
 * Historically added Lean paths containing `@` across all local refs.
 * Best-effort read-only probe; returns [] when git history is unavailable.
 */
export function historicalAtLeanPaths(repoRoot = REPO_ROOT) {
  try {
    const out = execFileSync(
      "git",
      ["-c", "diff.rename=false", "log", "--all", "--pretty=format:",
        "--name-only", "--diff-filter=A", "-z"],
      { cwd: repoRoot, encoding: "utf8", maxBuffer: 512 * 1024 * 1024 },
    );
    return [...new Set(out.split("\0").filter((p) => p.endsWith(".lean") && p.includes("@")))]
      .sort();
  } catch {
    return [];
  }
}

/**
 * Inventory git-tracked paths that contain `@`. Declaring names are best-effort
 * and come from the skipLean classifier over the working-tree file.
 *
 * @param {object} [options]
 * @param {string} [options.repoRoot]
 * @param {string[]} [options.tracked] Injected tracked-file list (tests).
 * @param {boolean} [options.enrichNames=true] Run the classifier for names.
 */
export function committedAtInventory(options = {}) {
  const {
    repoRoot = REPO_ROOT,
    tracked = listTrackedFiles(repoRoot),
    enrichNames = true,
  } = options;
  const atPaths = tracked.filter((p) => p.includes("@")).sort();
  const leanPaths = atPaths.filter((p) => p.endsWith(".lean"));
  const paths = leanPaths.map((file) => {
    const entry = { path: file, names: [], classificationError: null };
    if (enrichNames) {
      try {
        const abs = path.join(repoRoot, file);
        const result = defPaths(abs, {
          source: fs.readFileSync(abs, "utf8"),
          skipLean: true,
        });
        entry.names = result.defs.map((d) => d.name).filter(Boolean);
      } catch (error) {
        entry.classificationError = String(error?.message || error).slice(0, 200);
      }
    }
    return entry;
  });
  return {
    trackedFiles: tracked.length,
    totalAtPaths: atPaths.length,
    leanAtPaths: leanPaths.length,
    // Non-Lean tracked paths (e.g. versioned static assets) are listed for
    // completeness; the migration scope is Lean module paths only.
    nonLeanAtPaths: atPaths.filter((p) => !p.endsWith(".lean")),
    paths,
  };
}

function walkLeanFiles(rootDir, partOnly) {
  const files = [];
  (function walk(dir) {
    let entries;
    try {
      entries = fs.readdirSync(dir, { withFileTypes: true });
    } catch {
      return;
    }
    for (const entry of entries) {
      const abs = path.join(dir, entry.name);
      if (entry.isDirectory()) walk(abs);
      else if (entry.isFile() && entry.name.endsWith(".lean") &&
        (!partOnly || /^Part.*\.lean$/.test(entry.name))) {
        files.push(abs);
      }
    }
  })(rootDir);
  return files.sort();
}

/**
 * SkipLean sweep of proposed destinations. Every declaration whose proposed
 * path keeps a raw `@` or a non-ASCII segment is returned as a violation row.
 *
 * @param {object} [options]
 * @param {string} [options.repoRoot]
 * @param {string[]} [options.roots] Top-level directories to walk (default `["Def"]`).
 * @param {boolean} [options.partOnly] Restrict walks to `Part*.lean` files.
 * @param {string[]} [options.files] Explicit repo-relative file list (tests).
 * @param {(abs:string, rel:string)=>string} [options.sourceFor] Source override (tests).
 */
export function sweepProposed(options = {}) {
  const {
    repoRoot = REPO_ROOT,
    roots = ["Def"],
    partOnly = false,
    files = null,
    sourceFor = null,
  } = options;

  let absFiles;
  if (files) {
    absFiles = files.map((f) => (path.isAbsolute(f) ? f : path.join(repoRoot, f)));
  } else {
    absFiles = roots.flatMap((top) => {
      const base = path.join(repoRoot, top);
      return fs.existsSync(base) ? walkLeanFiles(base, partOnly) : [];
    });
  }

  const rows = [];
  const errors = [];
  let proposedDestinations = 0;
  const t0 = Date.now();
  for (const abs of absFiles) {
    const rel = path.relative(repoRoot, abs).replace(/\\/g, "/");
    let result;
    try {
      const source = sourceFor ? sourceFor(abs, rel) : fs.readFileSync(abs, "utf8");
      result = defPaths(abs, { source, skipLean: true });
    } catch (error) {
      errors.push({ file: rel, message: String(error?.message || error).slice(0, 160) });
      continue;
    }
    for (const def of result.defs) {
      if (!def.expected) continue;
      proposedDestinations += 1;
      const badSegments = segmentViolations(def.expected);
      if (badSegments.length) {
        rows.push({
          destination: def.expected,
          name: def.name,
          source: rel,
          line: def.line ?? null,
          badSegments,
        });
      }
    }
  }
  return {
    roots: files ? null : roots,
    partOnly: files ? null : partOnly,
    scannedFiles: absFiles.length,
    proposedDestinations,
    violationRows: rows.length,
    uniqueViolationDestinations: new Set(rows.map((r) => r.destination)).size,
    rows,
    parseFailures: errors.length,
    errors: errors.slice(0, 50),
    elapsedMs: Date.now() - t0,
  };
}

/** Group inventory rows by their (pre-fix) destination, preserving order. */
export function groupRowsByDestination(rows) {
  const groups = new Map();
  for (const row of rows) {
    const key = row.destination;
    if (!groups.has(key)) groups.set(key, []);
    groups.get(key).push(row);
  }
  return groups;
}

function markdownCell(text) {
  return String(text ?? "").replace(/\|/g, "\\|").replace(/\n/g, " ");
}

/**
 * Render a saved sweep report (or live report) plus the committed inventory as
 * a migration-planning Markdown document.
 */
export function renderInventoryMarkdown(options = {}) {
  const {
    baseline = null,
    live = null,
    committed = null,
    historicalLeanPaths = [],
    commit = currentCommit(),
    generatedAt = new Date().toISOString(),
  } = options;

  const source = baseline || live;
  const rows = source?.rows ?? [];
  // Saved pre-fix baselines use `atRows`; live reports use `violationRows`.
  const rowCount = baseline ? (baseline.atRows ?? rows.length) : (live?.violationRows ?? rows.length);
  const uniqueCount = baseline
    ? (baseline.uniqueAtDestinations ?? new Set(rows.map((r) => r.destination)).size)
    : (live?.uniqueViolationDestinations ?? new Set(rows.map((r) => r.destination)).size);
  const queueRows = rows.filter((r) => /(^|\/)Part[^/]*\.lean$/.test(r.source || "")).length;
  const groups = groupRowsByDestination(rows);

  const lines = [];
  lines.push("# `@`-segment destination inventory");
  lines.push("");
  lines.push(`- Generated: \`${generatedAt}\``);
  lines.push(`- Repository: \`math-proof/lemma\` @ \`${commit}\` (branch \`main\`)`);
  lines.push("- Generator: `node scripts/atSignInventory.js --from <scan.json> --markdown`");
  lines.push("- Mode: **read-only**; nothing under `Def/` was touched or renamed.");
  lines.push("");
  lines.push("## Summary");
  lines.push("");
  if (committed) {
    lines.push(`- Git-tracked files inspected: **${committed.trackedFiles}**`);
    lines.push(`- Tracked paths containing \`@\`: **${committed.totalAtPaths}**` +
      ` (Lean module paths: **${committed.leanAtPaths}**` +
      `, non-Lean asset paths: **${committed.nonLeanAtPaths.length}**)`);
  }
  if (source) {
    lines.push(`- Sweep: **${source.scannedFiles ?? "?"}** Lean file(s),` +
      ` **${source.proposedDestinations ?? "?"}** proposed destination(s),` +
      ` **${source.parseFailures ?? 0}** parser failure(s)`);
  }
  lines.push(`- Declaration rows whose **proposed** destination contains \`@\`: **${rowCount}**`);
  lines.push(`- Unique proposed destinations containing \`@\`: **${uniqueCount}**`);
  if (queueRows) {
    lines.push(`- Of those rows, **${queueRows}** are in the \`Part*.lean\` queue files.`);
  }
  lines.push("");
  lines.push("## Important interpretation");
  lines.push("");
  lines.push("The rows below are **proposed canonical destinations** emitted by the");
  lines.push("classifier (`scripts/defPath.js`), not files currently on disk. At the");
  lines.push("generation commit there are no git-tracked `Def/...` paths containing `@`;");
  lines.push("the `@` reached only the generated destination strings and would have");
  lines.push("produced unimportable Lean module paths had those proposals been applied.");
  lines.push("This inventory is the work list for a deliberate, separate migration.");
  if (historicalLeanPaths.length) {
    lines.push("");
    lines.push(`A read-only \`git log --all\` check found **${historicalLeanPaths.length}**` +
      " historical Lean path(s) containing `@` that are not in `HEAD`:");
    for (const p of historicalLeanPaths.slice(0, 20)) lines.push(`- \`${p}\``);
  }
  lines.push("");
  lines.push("## Inventory (grouped by proposed destination)");
  lines.push("");
  if (!groups.size) {
    lines.push("No `@`-bearing proposed destinations in this report.");
  } else {
    lines.push("| # | Proposed destination containing `@` | Declaring name(s) | Source location(s) |");
    lines.push("| ---: | --- | --- | --- |");
    let index = 0;
    for (const [destination, group] of groups) {
      index += 1;
      const names = [...new Set(group.map((r) => r.name).filter(Boolean))]
        .map((n) => `\`${markdownCell(n)}\``).join("<br>");
      const sources = group
        .map((r) => `\`${markdownCell(r.source)}${r.line ? `:${r.line}` : ""}\``)
        .join("<br>");
      lines.push(`| ${index} | \`${markdownCell(destination)}\` | ${names} | ${sources} |`);
    }
  }
  lines.push("");
  return lines.join("\n");
}

function parseArgs(argv) {
  const options = new Map();
  const positionals = [];
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--json" || arg === "--markdown" || arg === "--check" || arg === "--part-only") {
      options.set(arg, true);
    } else if (arg === "--from" || arg === "--roots" || arg === "--out") {
      const value = argv[++i];
      if (!value || value.startsWith("-")) throw new Error(`${arg} requires a value`);
      options.set(arg, value);
    } else if (arg.startsWith("-")) {
      throw new Error(`Unexpected argument: ${arg}`);
    } else {
      positionals.push(arg);
    }
  }
  return { options, positionals };
}

function cli() {
  let parsed;
  try {
    parsed = parseArgs(process.argv.slice(2));
  } catch (error) {
    console.error(`${error.message || error}`);
    console.error("Usage: node scripts/atSignInventory.js [--json] [--check] " +
      "[--roots=Def,...] [--part-only] | --from <scan.json> --markdown [--out <file.md>]");
    process.exitCode = 1;
    return;
  }
  const { options } = parsed;

  // Render a saved sweep snapshot as Markdown (read-only with respect to repo).
  if (options.has("--from")) {
    const baseline = JSON.parse(fs.readFileSync(path.resolve(options.get("--from")), "utf8"));
    const committed = committedAtInventory();
    const markdown = renderInventoryMarkdown({
      baseline,
      committed,
      historicalLeanPaths: historicalAtLeanPaths(),
    });
    if (options.has("--out")) {
      fs.writeFileSync(path.resolve(options.get("--out")), markdown);
      console.error(`wrote ${options.get("--out")}`);
    } else {
      process.stdout.write(markdown + "\n");
    }
    return;
  }

  const roots = options.has("--roots")
    ? options.get("--roots").split(",").map((s) => s.trim()).filter(Boolean)
    : ["Def"];
  const committed = committedAtInventory();
  const live = sweepProposed({ roots, partOnly: options.has("--part-only") });
  const report = {
    commit: currentCommit(),
    generatedAt: new Date().toISOString(),
    committed,
    proposed: live,
  };

  if (options.has("--json")) {
    console.log(JSON.stringify(report, null, 2));
  } else {
    console.log(`commit ${report.commit}  ${report.generatedAt}`);
    console.log(`tracked @ paths: ${committed.totalAtPaths} ` +
      `(Lean ${committed.leanAtPaths}, non-Lean ${committed.nonLeanAtPaths.length})`);
    console.log(`swept ${live.scannedFiles} files, ${live.proposedDestinations} proposed, ` +
      `${live.violationRows} @/non-ASCII violation rows ` +
      `(${live.uniqueViolationDestinations} unique destinations), ` +
      `${live.parseFailures} parser failures, ${live.elapsedMs} ms`);
    for (const row of live.rows.slice(0, 100)) {
      console.log(`VIOLATION ${row.destination}  <- ${row.name} (${row.source}${row.line ? `:${row.line}` : ""})`);
    }
    for (const item of committed.paths) {
      console.log(`TRACKED ${item.path}  names=${item.names.join(",") || "?"}`);
    }
  }

  if (options.has("--check") &&
      (committed.leanAtPaths > 0 || live.violationRows > 0)) {
    process.exitCode = 1;
  }
}

const isMain =
  process.argv[1] &&
  pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url;

if (isMain) cli();
