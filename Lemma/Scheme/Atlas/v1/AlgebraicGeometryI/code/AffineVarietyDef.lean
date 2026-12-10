module
public import Initialize.Tactic.Attr.Basic
public import Instance.v1.Atlas.AlgebraicGeometryI.code.AffineVarietyDef
open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory


/--
[IsAffineVariety.isAffine](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/AffineVarietyDef.lean)
-/
@[path]
private lemma main
  {k : Type u} [Field k]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsAffineVariety k X] :
-- imply
  IsAffine X :=
-- proof
  ⟨IsAffineVariety.toSpecΓ_isIso k⟩


-- created on 2026-10-23
-- updated on 2026-12-10
