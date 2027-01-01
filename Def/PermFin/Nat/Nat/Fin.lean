module
public import Mathlib
@[expose] public section


namespace Equiv.Perm

/-- Helper: Count of k with j ≤ k < p and σ(k) > σ(p). This is the number of shifts
from blocks j, ..., p-1 when tracking position p. -/
def shiftCount {n : ℕ} (σ : Perm (Fin n)) (p : Fin n) (j : ℕ) : ℕ :=
  (Finset.filter (fun k : Fin n => j ≤ k.val ∧ k.val < p.val ∧ σ k > σ p) Finset.univ).card

end Equiv.Perm
