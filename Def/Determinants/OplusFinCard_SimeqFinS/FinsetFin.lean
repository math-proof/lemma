module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- Equivalence that sorts indices so that P elements come first (as Sum.inl)
    and Pᶜ elements come second (as Sum.inr). This uses `finSumEquivOfFinset`. -/
noncomputable def sortEquivPQ {m : ℕ} (P : Finset (Fin m)) : Fin P.card ⊕ Fin (m - P.card) ≃ Fin m :=
  finSumEquivOfFinset rfl (by rw [Finset.card_compl, Fintype.card_fin])

end AlgebraicCombinatorics.Determinants
