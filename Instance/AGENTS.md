# Instance

- Holds `instance` declarations only. Other declaration kinds have their own sibling folder (see the parent [root](../AGENTS.md)).
- New instances created should follow the canonical path from `node scripts/instancePath.js`.
- Until `NDArray` is renamed to `Tensor` and the old `Tensor` is retired, replace every `NDArray` in the computed instance path with `Tensor`, including in the filename. Keep the current Lean type name in the declaration.
- Use `node scripts/instanceMove.js` to move instances.
- Everything else is inherited from the parent `AGENTS.md`.
