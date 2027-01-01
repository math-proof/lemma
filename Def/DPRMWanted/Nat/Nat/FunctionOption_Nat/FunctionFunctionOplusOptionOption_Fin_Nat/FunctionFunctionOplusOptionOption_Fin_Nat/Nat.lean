module
public import Mathlib.Computability.RE
@[expose] public section


namespace MathlibExt.NumberTheory.DPRMWanted

/-- The bound `Q(v, u)` for the bounded-quantifier argument. -/
def dpBQ_Q {α : Type} (m : ℕ) (F G : (Option (Option α) ⊕ Fin m → ℕ) → ℕ)
    (v : Option α → ℕ) (u : ℕ) : ℕ :=
  F (Sum.elim (Option.elim' (v none) v) (fun _ => u)) +
    G (Sum.elim (Option.elim' (v none) v) (fun _ => u)) + v none + u + 1

end MathlibExt.NumberTheory.DPRMWanted
