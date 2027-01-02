# LLM-Assisted Proving
Below are guidelines and prompts for using LLMs to write and refactor Lean 4 proofs in this repository.

## Folder Agent Rules
- Each agent is assigned a folder `$AgentFolder` containing `AGENTS.md`, where `$AgentName` is the basename of `$AgentFolder`.
- A child `AGENTS.md` inherits the rules of the parent `AGENTS.md`.
- If the required agent `$AgentName` is absent from the Agents-window session list, notify @[root](./AGENTS.md) to create a new top-level task session titled `$AgentName` in the current workspace with the initial prompt: `You're $AgentName, read $AgentFolder/AGENTS.md.`

## Assignment Rule
If $Assigner wants to edit files beyond his scoped folder, how does he determine $Assignee for a task?
- for single file editing:
  - locate the nearest AGENTS.md, starting in the file’s directory and walking up
- for multiple files editing:
  - determine the each AGENTS.md for each file using previous step
  - determine the common parent folder (containing AGENTS.md) for multiple AGENTS.md discovered in previous step

## Inter-session Protocol
Inter-session communication should forward necessary context in English to avoid misunderstanding. Check if the session-messaging tool is enabled:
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
- Git operations:
  - Stay on `main`. Do not switch branches.
  - Never combine `git add --force` with `--intent-to-add`, regardless of option order or spelling.
- Edit privileges:
  - An agent may edit files under `tmp/`, including:
    - scratch files, probes, bisect scripts and ad-hoc tests.
    - agent-specific temporary files under `tmp/$agentName/`, where `$agentName` is the lowercase form of `$AgentName`:
      - `<task>.md` — task prompt.
      - `<task>.txt` — todo list, ordered by `scripts/topological_sort.js` if necessary.
      - Other files — task-specific scripts, logs and intermediate results.
  - Except for `tmp/`, an agent seeking to edit files outside its own scope must either: 
    - coordinate with the responsible folder agent via the inter-session protocol above, or
    - run a prebuilt `scripts/` tool that applies the change algorithmically.
  - If a Windows IDE agent can't edit WSL files, run `node scripts/uncIoCheck.js` inside WSL and follow its diagnostic instructions.
- Coding rules:
  - When migrating open-source projects, consult read-only Lean projects under `/mnt/e/github/` for missing definitions. Leave `sorry` if a proof is too difficult to complete.
  - Prefer generalized field notation `x.method ..` over `ClassName.method x ..` whenever Lean can infer the receiver, even if no automated warning is issued.
