# Syntax

- Syntax owns user-defined `syntax` declarations and their associated `macro_rules` and `elab_rules`. Keep each production and its rules together in the same file.
- Macro owns inline `macro` declarations under [Syntax/Macro/](Macro/AGENTS.md). Coordinate changes in that subtree with Macro.
- Elab owns inline `elab` declarations under [Syntax/Elab/](Elab/AGENTS.md). Coordinate changes in that subtree with Elab.
- When creating or refactoring a syntax declaration, run `node scripts/syntaxPath.js <file.lean>`. Use the reported canonical `expected` path for placement and resolve any reported warnings. If the grammar is unsupported or has no canonical path, choose a descriptive path consistent with the grammar.
- For a relocation needed by the requested work, preview `node scripts/syntaxMove.js --syntax <name|@line> --dry-run <file.lean>`. Review the destination and affected callers, then rerun without `--dry-run`. For a grammar without a canonical path, supply an explicit destination such as `--to Syntax/Term/Name.lean`.
- After relocation, rerun `node scripts/syntaxPath.js` on the destination and on the source if it remains. Verify the affected Lean modules and callers, and follow the root AGENTS.md scope and operation rules.
- Everything else is inherited from the parent [root](../AGENTS.md).
