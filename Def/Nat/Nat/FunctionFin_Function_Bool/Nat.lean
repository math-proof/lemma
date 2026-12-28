module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
@[expose] public section


/-- The weight (binary encoding) of a matrix. -/
def Nat.Wt (m n : ℕ) (x : Fin m → Fin n → Bool) : ℕ :=
  ∑ r : Fin m, ∑ s : Fin n, (if x r s = true then 1 else 0) * 2 ^ (r.val * n + s.val)
