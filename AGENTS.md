# LLM-Assisted Proving

To formalize a mathematical statement described in natural language, handle the informal content to [Lemma](Lemma/AGENTS.md) agent who will create a lemma path for this statement, visualize it with latex rendering via [client](client/AGENTS.md) agent and deploy via [server](server/AGENTS.md) agent.
Below are guidelines and prompts for using LLMs to write and refactor Lean 4 proofs in this repository.

## AGENTS.md hierarchy
- Each agent is assigned a folder containing AGENTS.md, with agent name = folder name, e.g. Nat → `Lemma/Nat`.
- A child AGENTS.md inherits the rules of the parent AGENTS.md.

## Assignment Rule
If $Assigner wants to edit files beyond his scoped folder, how does he determine $Assignee for a task?
- for single file editing:
  - locate the nearest AGENTS.md, starting in the file’s directory and walking up
- for multiple files editing:
  - determine the each AGENTS.md for each file using previous step
  - determine the common parent folder (containing AGENTS.md) for multiple AGENTS.md discovered in previous step

## Inter-agent protocol
- Inter-agent communication should forward necessary context to avoid misunderstanding.
- Grok Bot and Codex deliver every message themselves, so the programmer is not a courier.
- Cursor and Trae can't deliver messages between chat agents, either
  - the programmer is a courier who will paste the prompt prepared by the current agent to the target agent, or
  - they need spawn sub coding agents who will take charge of the target folder and abide by its AGENTS.md within it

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
    - report the results of $Assignee's task.

## Edit Privilege
- Scratch/temp files (probes, bisect scripts, ad-hoc `tmp_*` / `probe_*` / `test_*` files) live in the gitignored `tmp/` folder, not at the repo root.
- Stay on `main`. Do not switch to any other branch; merge changes into `main` instead.
- Never edit lean-toolchain, lakefile.toml, .lake/ manually.
- An agent may run executables under `scripts/` even though a script can modify files beyond that agent's own scope.
- Direct hand-edits outside its scope are not allowed, to edit a file outside its own scope, an agent must either: 
  - coordinate with the agent that owns that scope (via inter-agent protocol above), or
  - run a prebuilt `scripts/` tool that applies the change algorithmically.

## Control Agent
You'll act as Control Agent responsible to infer what entry to process next and feed it to a spawned Sub Coding Agent who will follow ${given-prompt}.md until there is no next entry to process.