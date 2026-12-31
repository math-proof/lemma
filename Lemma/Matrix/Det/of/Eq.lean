import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
open Matrix


/-- The determinant is congruent: equal square matrices have equal determinants. -/
@[path]
private lemma main
  {α : Type*} {m : Type*}
  [CommRing α] [Fintype m] [DecidableEq m]
-- given
  {A B : Matrix m m α}
  (h : A = B) :
-- imply
  A.det = B.det := by
-- proof
  rw [h]


-- created on 2026-12-31
-- updated on 2026-12-31
