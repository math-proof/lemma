module
public import Mathlib
@[expose] public section


namespace Equiv.Perm

/-- Number of j < i with σ(j) < σ(i). This counts positions before i with smaller values. -/
def smallerBefore {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.filter (fun j : Fin n => j < i ∧ σ j < σ i) Finset.univ).card

/-- Number of j < i with σ(j) > σ(i). This counts inversions with i as second element. -/
def largerBefore {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.filter (fun j : Fin n => j < i ∧ σ j > σ i) Finset.univ).card

end Equiv.Perm
