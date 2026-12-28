# Notation

- Holds `notation` declarations and the infix family (`infix`, `infixl`, `infixr`, `prefix`, `postfix`) only. Other declaration kinds have their own sibling folder (see the parent [root](../AGENTS.md)).
- Everything else is inherited from the parent `AGENTS.md`.

## Creating or refactoring notation

1. Run `node scripts/notationPath.js <file.lean>` from the repository root. Resolve warnings and use the canonical path reported for each declaration.
2. If the requested work requires relocation, preview one declaration at a time with `node scripts/notationMove.js --notation <name|@line> --dry-run <file.lean>`. Select the declaration by name or line number (for example, `@12`). Review the destination and affected imports.
3. Apply the reviewed move with `node scripts/notationMove.js --notation <name|@line> <file.lean>`. Rerun `notationPath.js` on the destination and on the source if it still exists. Verify the affected modules and their callers with `lake build` using `LEAN_NUM_THREADS=2`.
