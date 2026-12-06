# Initialize

- Holds `initialize` declarations only. Other declaration kinds have their own sibling folder (see the parent [md](../AGENTS.md)).
- Everything else is inherited from the parent `AGENTS.md`.

## Tactic suggestions

- For `LHS.is.RHS` tagged with `@[mp]` / `@[mpr]`, prefer the generated one-direction lemmas `RHS.of.LHS` / `LHS.of.RHS` over calling `.mp` / `.mpr` on the iff.
- For `LHS.eq.RHS` tagged with `@[comm]`, prefer the generated commutative lemma `RHS.eq.LHS` over `simp [← LHS.eq.RHS]` or `rw [LHS.eq.RHS.symm]`.
