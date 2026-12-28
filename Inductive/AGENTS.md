# Inductive

- Holds `inductive` declarations only. Other declaration kinds have their own sibling folder (see the parent [root](../AGENTS.md)).
- Everything else is inherited from the parent `AGENTS.md`.

## Placement and relocation

Run these commands from the repository root. When creating or refactoring an inductive declaration, run `node scripts/inductivePath.js <file.lean>`. Resolve classification warnings and use the reported canonical module path for placement.

If the requested work requires relocation, move one declaration at a time. Replace `<name|@line>` with the declaration name or its current line number prefixed by `@`.

1. Preview the move with `node scripts/inductiveMove.js --inductive <name|@line> --dry-run <file.lean>`. Check the destination and proposed caller import changes.
2. Apply the reviewed move with `node scripts/inductiveMove.js --inductive <name|@line> <file.lean>`.
3. Rerun `node scripts/inductivePath.js <file.lean>` on the destination and any remaining source. Verify that callers import the correct modules. With `LEAN_NUM_THREADS=2` exported, run `lake build <Module.Name>` for the affected modules and callers, including callers of a retired source.
