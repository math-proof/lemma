/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/LinearAlgebra/Matrix/Toeplitz.lean -/
module

public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Order
public import Def.LinearAlgebra.Matrix.Toeplitz
public import Lemma.Matrix.Toeplitz
open MetaMathlibExt Matrix

public section

/-- Dimension 1: every `1 × 1` real matrix is Toeplitz. -/
example : IsToeplitzMatrix (n := 0) ![![(7 : ℝ)]] := by
  refine Toeplitz (c := fun _ => (7 : ℝ)) ?_
  intro i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp

