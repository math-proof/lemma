# Macro

- Macro owns inline `macro` declarations under `Syntax/Macro/`. Keep `macro_rules` and `elab_rules` with their corresponding `syntax` declarations in the parent Syntax scope.
- Inherit the [Syntax](../AGENTS.md) and [root](../../AGENTS.md) instructions, including scope and authorization rules. Run commands from the repository root.
- When creating or refactoring a macro, run `node scripts/syntaxPath.js <file.lean>`. Use the canonical `expected` path under `Syntax/Macro/`, resolve warnings and rerun the check. If the grammar is unsupported or lacks a canonical path, choose a descriptive destination under `Syntax/Macro/` based on the production's category.
- When relocation is needed, preview `node scripts/syntaxMove.js --syntax @10 --dry-run <file.lean>`, replacing `@10` with the declaration's line. For an explicit destination, add an option such as `--to Syntax/Macro/Term/Name.lean`. Review the destination and affected callers, then rerun without `--dry-run`.
- Recheck the destination and any remaining source with `syntaxPath.js`. Build the affected Lean modules and callers.
