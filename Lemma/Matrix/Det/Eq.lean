import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Initialize.Tactic.Attr.Basic
open Matrix


/-- The determinant is congruent: equal square matrices have equal determinants. -/
@[path]
private lemma main
  [CommRing α] [Fintype m] [DecidableEq m]
  {A B : Matrix m m α}
-- given
  (h : A = B) :
-- imply
  A.det = B.det := by
-- proof
  rw [h]


-- created on 2020-02-10
