# Class

- Holds `class` declarations only. Other declaration kinds have their own sibling folder (see the parent [root](../AGENTS.md)).
- Everything else is inherited from the parent `AGENTS.md`.

## Creating or refactoring classes

1. From the repository root, run `node scripts/classPath.js <file.lean>` when creating or refactoring a class. Use the canonical path it reports for placement.
2. If the requested work requires relocation, preview one class at a time with `node scripts/classMove.js --class <name|@line> --dry-run <file.lean>`. Select the class by name or declaration line (for example, `@42`). Review the destination and importer changes.
3. Apply the reviewed move with `node scripts/classMove.js --class <name|@line> <file.lean>`.
4. Rerun `classPath.js` on the destination and on the source if it still exists. Check affected callers and verify that the changed modules and their direct importers build under the parent build rules.
