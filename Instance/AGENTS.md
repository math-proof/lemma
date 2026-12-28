# Instance

- Holds `instance` declarations only. Other declaration kinds have their own sibling folder (see the parent [root](../AGENTS.md)).
- When creating or refactoring an instance, run `node scripts/instancePath.js <file.lean>` on the new or revised declaration. Use the canonical result for placement. Recheck after refactoring because the suggested path may change.
- Until `NDArray` is renamed to `Tensor` and the old `Tensor` is retired, replace every `NDArray` in the computed instance path with `Tensor`, including in the filename. Keep the current Lean type name in the declaration.
- When the requested work requires relocation, use `instanceMove.js` within the existing scope and authorization rules.
  1. Preview with `node scripts/instanceMove.js --instance <name|@line> --dry-run <file.lean>`. Select the instance by name or declaration line (for example, `@42`). If the destination needs the Tensor substitution above, pass `--to <Module.Path>` in both commands.
  2. Check the proposed destination and affected callers, then repeat the command without `--dry-run`.
  3. Rerun `node scripts/instancePath.js <file.lean>` on the destination and check the classification against the placement rule above. Build the affected modules with `lake build <module>` and verify callers as described below.
- After modifying a Lean file, run `node scripts/blast_radius.js --build <lean-file-or-module>` to check affected callers; use `--deep --build` after moving or generalizing an instance. Fix failures within Instance scope, or report failures in another agent's scope.
- Everything else is inherited from the parent `AGENTS.md`.
