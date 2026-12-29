# LLM-Assisted Proving

To formalize a mathematical statement described in natural language, handle the informal content to [Lemma](Lemma/AGENTS.md) agent who will create a lemma path for this statement, visualize it with latex rendering via [client](client/AGENTS.md) agent and deploy via [server](server/AGENTS.md) agent.
Below are guidelines and prompts for using LLMs to write and refactor Lean 4 proofs in this repository.

## AGENTS.md Rules
- Each agent is assigned a folder containing AGENTS.md, with agent name = folder name, e.g. Nat → `Lemma/Nat`.
- A child AGENTS.md inherits the rules of the parent AGENTS.md.
- If the task session of the required agent $AgentName is not present in the Agents-window session list, notify @[root](./AGENTS.md) to create a top-level new task session titled $AgentName under the current workspace (possibly via UI automation), with initial prompt: You're $AgentName, read AGENTS.md.

## Assignment Rule
If $Assigner wants to edit files beyond his scoped folder, how does he determine $Assignee for a task?
- for single file editing:
  - locate the nearest AGENTS.md, starting in the file’s directory and walking up
- for multiple files editing:
  - determine the each AGENTS.md for each file using previous step
  - determine the common parent folder (containing AGENTS.md) for multiple AGENTS.md discovered in previous step

## Inter-session Protocol
Inter-session communication should forward necessary context to avoid misunderstanding. Check if the session-messaging tool is enabled:
- √. If Coding agents deliver messages themselves, the programmer is not a courier.
- ×. If Coding agents can't deliver messages themselves, either
  - spawn sub coding agents who will take charge of the target folder and abide by its AGENTS.md within it, or
  - tell the programmer as a courier to paste the prompt prepared by the assigner agent to the assignee agent

### Instruction Protocol ($Assigner → $Assignee)
$Assigner hands a one-shot instruction as a self-contained prompt to $Assignee.
```markdown
From: $Assigner
To: $Assignee

## Goal
describe $Assigner's issues, tasks assigned to $Assignee and the expected outcome.
```

### Conversation Protocol ($Assigner ⇄ $Assignee)
$Assigner handshakes with $Assignee in a conversation, requesting results from $Assignee as inputs to subsequent work.
#### Assigner side
```markdown
From: $Assigner
To: $Assignee

## Goal
describe $Assigner's issues, tasks assigned to $Assignee and the expected outcome.

## Report requested
list items needed as inputs to subsequent work on $Assigner's side
```

#### Assignee side
```markdown
From: $Assignee
To: $Assigner

## Report delivered
report the results of $Assignee's task as inputs to $Assigner's subsequent work.
```

## Operation Guidelines
- Prefer generalized field notation `x.method ...` over `ClassName.method x ...` whenever Lean can infer the receiver, even if no automated warning is issued.
- When migrating open-source projects, consult read-only Lean projects under `/mnt/e/github/` for missing definitions. Leave `sorry` if a proof is too difficult to complete.
- Scratch/temp files (probes, bisect scripts, ad-hoc `tmp_*` / `probe_*` / `test_*` files) live in the gitignored `tmp/` folder, not at the repo root.
- Stay on `main`. Do not switch to any other branch; merge changes into `main` instead.
- Keep ignored files out of the Git index. Never run `git add -f -N` or use any equivalent forced intent-to-add operation, including reordered, combined (`-fN`), or long options (`--force --intent-to-add`).
- Never edit lean-toolchain, lakefile.toml, .lake/ manually.
- An agent may run executables under `scripts/` even though a script can modify files beyond that agent's own scope.
- Build modules with `lake build <module>` or check files with `lake lean <file>`, `lake env lean <file>` or `lean <file>`. If `lake` or `lean` is queued or killed, please check `tmp/lean-build-guard.log`. 
- Direct hand-edits outside its scope are not allowed, to edit a file outside its own scope, an agent must either: 
  - coordinate with the agent that owns that scope (via inter-session protocol above), or
  - run a prebuilt `scripts/` tool that applies the change algorithmically.
- If an IDE agent runs on Windows and can't edit WSL files, test its native Read and Edit tools with these exact UNC paths.
  - **Read test** — Open `\\wsl.localhost\Ubuntu-22.04\home\cosmos\github\lean\AGENTS.md`.
  - **Write test** — Create `\\wsl.localhost\Ubuntu-22.04\home\cosmos\github\lean\tmp\test.txt` with `hello`, replace it with `world`, then read it back. If the file already exists, use a unique filename in the same folder. Delete only the file you created.
