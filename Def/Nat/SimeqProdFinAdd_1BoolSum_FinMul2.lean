module
public import Theorem.Combinatorics.Enumerative.CubicLatticeColoredMotzkin.Part2
@[expose] public section
open MetaMathlibExt


/-- Pointwise equivalence of steps. -/
def Nat.stepEquiv (n : ℕ) : (Fin (n + 1) × Bool) ≃ Sum Bool (Fin (2 * n)) :=
  ⟨cubeToMotzkinStep n, motzkinToCubeStep n, step_left_inv n, step_right_inv n⟩
