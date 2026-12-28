# Abbrev

- Holds `abbrev` declarations only. Other declaration kinds have their own sibling folder (see the parent [root](../AGENTS.md)).
- Everything else is inherited from the parent `AGENTS.md`.

## Abbreviation placement

When creating or refactoring an abbreviation, run `node scripts/defPath.js <file.lean>` from the repository root. Resolve classification warnings and use the reported canonical path for placement.

If the requested work requires relocation, preview the move and inspect the proposed destination and imports. Always specify `--def` with the qualified abbreviation name because the default selects a `def`.

```sh
node scripts/defMove.js --def <qualified-name> --dry-run <file.lean>
node scripts/defMove.js --def <qualified-name> <file.lean>
```

After the move, rerun `node scripts/defPath.js` on the destination and on the source if it remains. Check affected callers with `node scripts/blast_radius.js <file.lean>` and verify the affected modules and callers with `LEAN_NUM_THREADS=2 lake build <module> ...`. Follow the parent scope and authorization rules throughout.
