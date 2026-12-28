# Syntax

- Holds user-defined `syntax`, its `macro_rules` expansions (a `macro_rules` expands some `syntax` and must not stand alone in another folder), and related elaborator declarations. Do not put those in `Lemma/` or `Macro/`.
- When creating or refactoring a syntax declaration, run `node scripts/syntaxPath.js <file.lean>`. Use the reported canonical `expected` path for placement and resolve any reported warnings. If the grammar is unsupported or has no canonical path, choose a descriptive path consistent with the grammar.
- For a relocation needed by the requested work, preview `node scripts/syntaxMove.js --syntax <name|@line> --dry-run <file.lean>`. Review the destination and affected callers, then rerun without `--dry-run`. For a grammar without a canonical path, supply `--to Syntax/Term/Name.lean`. Keep each production with its associated `macro_rules`.
- After relocation, rerun `node scripts/syntaxPath.js` on the destination and on the source if it remains. Verify the affected Lean modules and callers, and follow the root AGENTS.md scope and operation rules.
- Everything else is inherited from the parent [root](../AGENTS.md).
