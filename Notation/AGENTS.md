# Notation

- Holds `notation` declarations and the infix family (`infix`, `infixl`, `infixr`, `prefix`, `postfix`) only. Other declaration kinds have their own sibling folder (see the parent [md](../AGENTS.md)).
- Everything else is inherited from the parent `AGENTS.md`.

## Proof convention
- In a proof, prefer `√` (`Root.sqrt` notation) over `Real.sqrt` at call sites when both mean the same thing. `√` is declared in [Polyroots.lean](Algebra/Polynomial/Polyroots.lean) as `notation:max (priority := 1001) "√" x:max => Root.sqrt x`.
