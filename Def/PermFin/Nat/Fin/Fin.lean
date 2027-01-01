module
public import Mathlib
@[expose] public section


namespace Equiv.Perm

/-- Helper: Count of elements k in (j, p) with σ(k) < σ(j). This is "A" in the proof outline. -/
def countSmallerBetweenWithJ {n : ℕ} (σ : Perm (Fin n)) (j p : Fin n) : ℕ :=
  (Finset.filter (fun k : Fin n => j.val < k.val ∧ k.val < p.val ∧ σ k < σ j) Finset.univ).card

/-- Helper: Count of elements k ≥ p with σ(k) < σ(j). This is "B" in the proof outline. -/
def countSmallerAtOrAfterP {n : ℕ} (σ : Perm (Fin n)) (j p : Fin n) : ℕ :=
  (Finset.filter (fun k : Fin n => k.val ≥ p.val ∧ σ k < σ j) Finset.univ).card

end Equiv.Perm
