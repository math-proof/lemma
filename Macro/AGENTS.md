# Macro

- Holds `macro` only — not `macro_rules`; those stay with their `syntax` in `Syntax/`. Other declaration kinds have their own sibling folder (see the parent [root](../AGENTS.md)).
- Everything else is inherited from the parent `AGENTS.md`.
- When creating or refactoring a macro, run `node scripts/syntaxPath.js <file.lean>` and use its canonical `expected` path for placement. Resolve reported warnings and rerun the check. If the grammar is unsupported or a canonical path is absent, review the production and choose an explicit destination within `Macro/`.
- When relocation is needed within the requested work, preview `node scripts/syntaxMove.js --syntax @10 --dry-run <file.lean>` (replace `@10` with the declaration's line). If necessary, specify `--to Macro/Term/Name.lean` for an explicit destination. Review the proposed move and affected callers, then rerun the same command without `--dry-run`. Recheck the destination with `syntaxPath.js`, verify affected modules and callers with Lean builds, and check any remaining source. Follow the parent scope and authorization rules for cross-folder changes.
