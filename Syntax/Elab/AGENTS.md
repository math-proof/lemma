# Elab

- Elab owns inline `elab` declarations under `Syntax/Elab/`. Keep `elab_rules` and `macro_rules` with their corresponding `syntax` declarations in the parent Syntax scope.
- Inherit the [Syntax](../AGENTS.md) and [root](../../AGENTS.md) instructions, including scope and authorization rules. Run commands from the repository root.
- When creating or refactoring an inline elaborator, run `node scripts/syntaxPath.js <file.lean>`. Use the canonical `expected` path under `Syntax/Elab/`, resolve warnings and rerun the check. If the grammar is unsupported or lacks a canonical path, choose a descriptive destination based on the declared parser category. For example, use `Syntax/Elab/Conv/` for `: conv` and `Syntax/Elab/Tactic/` for `: tactic`.
- When relocation is needed, preview `node scripts/syntaxMove.js --syntax @10 --dry-run <file.lean>`, replacing `@10` with the declaration's line. For an explicit destination, add an option such as `--to Syntax/Elab/Term/Name.lean`. Verify that the preview selects the intended declaration, destination and callers before rerunning without `--dry-run`.
- Recheck the destination and any remaining source with `syntaxPath.js`. Build the affected Lean modules and callers.
