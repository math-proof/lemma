module
public import Mathlib
@[expose] public section


namespace Equiv.Perm

/-- Helper: Count of elements j in (lo, hi) with σ(j) > σ(p). -/
def countLargerBetween {n : ℕ} (σ : Perm (Fin n)) (p : Fin n) (lo hi : ℕ) : ℕ :=
  (Finset.filter (fun j : Fin n => lo < j.val ∧ j.val < hi ∧ σ j > σ p) Finset.univ).card

/-- Helper: Count of elements j in (lo, hi) with σ(j) < σ(p). -/
def countSmallerBetween {n : ℕ} (σ : Perm (Fin n)) (p : Fin n) (lo hi : ℕ) : ℕ :=
  (Finset.filter (fun j : Fin n => lo < j.val ∧ j.val < hi ∧ σ j < σ p) Finset.univ).card

end Equiv.Perm
