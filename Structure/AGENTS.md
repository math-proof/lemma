# Structure

- Holds `structure` declarations only. Other declaration kinds have their own sibling folder (see the parent [root](../AGENTS.md)).
- Everything else is inherited from the parent `AGENTS.md`.

## Creating or refactoring structures

1. Run `node scripts/structurePath.js <file.lean>` on the file containing the new or refactored declaration. Resolve warnings and use the canonical path it reports for placement.
2. If the requested work requires relocation, preview it with `node scripts/structureMove.js --structure <name|@line> --dry-run <file.lean>`. Choose one declaration by name or line number, for example `@42`. Check the destination and affected imports.
3. Apply the reviewed move with `node scripts/structureMove.js --structure <name|@line> <file.lean>`. Run `structurePath.js` again on the destination and any remaining source. Verify that the affected modules and callers build under the parent rules.
