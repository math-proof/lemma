# LLM-Assisted Proving

Guidelines and prompts for using LLMs to write and refactor Lean 4 proofs in this repository.

## AGENTS.md hierarchy
- Agents form a DAG that mirrors the folder tree. An agent follows the `AGENTS.md` in its own folder **and** in every parent folder up to this root one; the nearest file wins on conflict.
- Each agent has a file `AGENTS.md`.
- A child file never restates a parent rule; it references the parent file instead.
- To formalize a mathematical statement described in natural language, handle the informal content to [Lemma](Lemma/AGENTS.md) agent who will create a lemma path for this statement, visualize it with latex rendering via [vue](client/components/AGENTS.md) agent and deploy via [mjs](server/AGENTS.md) agent using node.js .

## Sub-agents
- Each agent is assigned a folder ($AgentName = folder name, e.g. Nat → `Lemma/Nat` or `Theorem/Nat`), and is subordinate to its parent agents, thus the hierarchy of agents form a Directed Acyclic Graph.
- If multiple colleague agents should work cooperatively, ask its parent agent for help. 
- If an agent can't accomplish a task due to priviledge, ask its parent agent or the primary agent `md` for help.

## Inter-agent protocol
- Inter-agent communication should forward necessary context to avoid misunderstanding.
- Grok and Codex deliver every message themselves, so the programmer is not a courier.

### Instruction ($Assigner → $Assignee)
$Assigner hands a one-shot instruction to $Assignee. 
Write a self-contained prompt as a clickable to copy:
- `To: $Assignee; From $Assigner.`
- `## Goal`:
  - describe $Assigner's issues and the final goal.

### Conversation ($Assigner ⇄ $Assignee)
$Assigner handshakes with $Assignee in a conversation. 
It is same with previous protocol, plus a Report section from both sides:
- for $Assigner, append `## Report requested`:
  - list items needed for further/subsequent instructions
- for $Assignee, the Report is also a clickable to copy
  - `To: $Assigner; From $Assignee.`
  - `## Report delivered`:
    - return the results of $Assignee's task.

## Edit Privilege
- Scratch/temp files (probes, bisect scripts, ad-hoc `tmp_*` / `probe_*` / `test_*` files) live in the gitignored `tmp/` folder, not at the repo root.
- Stay on `main`. Do not switch to any other branch; merge changes into `main` instead.
- Never edit `lean-toolchain` or `lakefile.toml` manually.
- An agent may run executables under `scripts/` even though a script can modify files beyond that agent's own scope.
- Direct hand-edits outside its scope are not allowed, to edit a file outside its own scope, an agent must either: 
  - coordinate with the agent that owns that scope (via inter-agent communication above), or
  - run a prebuilt `scripts/` tool that applies the change algorithmically. 
