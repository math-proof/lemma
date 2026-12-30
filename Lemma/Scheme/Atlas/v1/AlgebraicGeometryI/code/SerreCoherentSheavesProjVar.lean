module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.v1.Atlas.AlgebraicGeometryI.code.SerreCoherentSheavesProjVar
open AlgebraicGeometry CategoryTheory TensorProduct Corollary19
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[pic_comm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreCoherentSheavesProjVar.lean)
-/
@[path]
private lemma main
  {R : Type u}
  [CommSemiring R]
  {a b : CommRing.Pic R} :
-- imply
  a * b = b * a :=
-- proof
  mul_comm a b
/-- Two invertible modules represent the same Picard class iff they are
isomorphic as `R`-modules. -/


-- created on 2026-10-23
-- updated on 2026-12-30