# Initialize

- Holds `initialize` declarations only. Other declaration kinds have their own sibling folder (see the parent [root](../AGENTS.md)).
- Everything else is inherited from the parent `AGENTS.md`.

## Creation and refactoring

- There is currently no `initializePath.js` / `initializeMove.js` pair or corresponding initialize-declaration support in the existing path and move scripts.
- Place new `initialize` declarations in the appropriate existing module under `Initialize/`, or create a descriptively named module there. When relocating a declaration, update its dependent imports through the owning agents.
- Verify creation and relocation with `lake build Initialize.<Module>` and targeted builds of affected importing modules, using the parent requirements for Lean compilation.
