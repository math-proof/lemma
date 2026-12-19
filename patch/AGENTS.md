# patch

Agent scope: `patch/` (agent name `patch`). Inherits the root [AGENTS.md](../AGENTS.md).

This folder is the transformers patching project: patch Hugging Face `transformers` and develop new model architectures.

## Reference

- The earlier patching project is `E:\github\patch` (github.com/meta-program/patch). Its `patch/transformers/` holds existing transformers patches (`modeling_utils.py`, `generation/`, `models/` for bert, qwen2, qwen3, llama, and others). Use it as reference; do not edit it unless the user asks.

## Rules

- Work only inside `patch/`. Anything outside is governed by the Edit Privilege in the root [AGENTS.md](../AGENTS.md).
- Stay on `main`. Do not commit unless the user asks.
- Scratch and temp files go in the gitignored `tmp/` folder.
- Do not create a `subst X:` drive; path lengths are kept within 234 bytes.
