# Def

- Holds `def` declarations only. Other declaration kinds have their own sibling folder (see the parent [lean](../AGENTS.md)).
- Maintain LaTeX rendering for proofs produced by the echo tactics. `Def/Tactic/Echo.lean` writes each goal and hypothesis through `Expr.toLatex` in `Def/Lean/PrettyPrinter/Latex/`. When a definition changes how it elaborates, update that printer so echo still renders it.
- Everything else is inherited from the parent `AGENTS.md`.
