# .cursor

Cursor project configuration for this checkout. Cursor reads `.cursor/rules/*.mdc` from the repository. This folder is not the machine app-data directory `~/.cursor` (`plans`, `plugins`, `projects`, `sandbox-policies`, `skills-cursor`).

- Owns `.cursor/` only: this `AGENTS.md` and `rules/*.mdc`.
- `rules/*.mdc` are the rules Cursor injects. A `.md` file in `rules/` is not a project rule. The legacy root file `.cursorrules` is not used.
- Do not copy `.github`, `.trae`, or `~/.cursor` into this folder.
- Everything else is inherited from the parent [lean](../AGENTS.md).
