module
public import Mathlib.Computability.RE
@[expose] public section


namespace MathlibExt.NumberTheory.DPRMWanted

/-- Variable map for the `Q` bound in the bounded-quantifier matrix. -/
def dpBQ_σQ {α : Type} (m : ℕ) :
    (Option (Option α) ⊕ Fin m) → ((Option α) ⊕ (Fin 3 ⊕ Fin m)) :=
  fun i => match i with
  | Sum.inl none => Sum.inl none
  | Sum.inl (some o) => Sum.inl o
  | Sum.inr _ => Sum.inr (Sum.inl 0)

/-- Variable map for the polynomial in the bounded-quantifier matrix. -/
def dpBQ_σP {α : Type} (m : ℕ) :
    (Option (Option α) ⊕ Fin m) → ((Option α) ⊕ (Fin 3 ⊕ Fin m)) :=
  fun i => match i with
  | Sum.inl none => Sum.inr (Sum.inl 2)
  | Sum.inl (some o) => Sum.inl o
  | Sum.inr j => Sum.inr (Sum.inr j)

end MathlibExt.NumberTheory.DPRMWanted
