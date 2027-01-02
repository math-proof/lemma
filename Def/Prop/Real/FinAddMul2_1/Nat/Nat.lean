module
public import Mathlib.Topology.UnitInterval
@[expose] public section


/-- `t` lies in an open gap cell of family `q` at scale `N`. -/
def ksBad (n N : ℕ) (q : Fin (2 * n + 1)) (t : ℝ) : Prop :=
  ∃ m : ℤ, m % ((2 * n + 1 : ℕ) : ℤ) = (q.val : ℤ)
    ∧ (m : ℝ) < (N : ℝ) * t ∧ (N : ℝ) * t < (m : ℝ) + 1
