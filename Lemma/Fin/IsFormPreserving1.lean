module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Structure.v1.Atlas.Buildings.code.GeometricAlgebra.CoordinateExamples
open Matrix CoordinateExamples
public section


@[path]
private lemma main
  {m : ℕ}
  [CommRing k]
  {F : Matrix (Fin m) (Fin m) k} :
-- imply
  IsFormPreserving F 1 := by
-- proof
  unfold IsFormPreserving
  simp [Matrix.transpose_one]


-- created on 2026-10-23
-- updated on 2026-11-29
