module
public import Initialize.Tactic.Attr.Basic
public import Instance.v1.Atlas.AlgebraicGeometryI.code.AffineVarietyDef
open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory


/--
[IsAffineVariety.globalSections_isReduced](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/AffineVarietySpec.lean)
-/
@[path]
private lemma main
  {k : Type u} [Field k]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsAffineVariety k X] :
-- imply
  _root_.IsReduced Γ(X, ⊤) := by
-- proof
  infer_instance

/--
[IsAffineVariety.appTop_finiteType](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/AffineVarietySpec.lean)
-/
@[path]
private lemma appTop_finiteType
  {k : Type u} [Field k]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsAffineVariety k X] :
-- imply
  RingHom.FiniteType ((X ↘ Spec (.of k)).appTop.hom) := by
-- proof
  have hX : IsAffine X := ⟨IsAffineVariety.toSpecΓ_isIso k⟩
  exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance

/--
[Theorem2_2_affineVariety_iff_spec_IsAffineVariety](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/AffineVarietySpec.lean)
-/
@[path]
private lemma theorem2_2_affineVariety_iff_spec_IsAffineVariety
  {k : Type u} [Field k] :
-- imply
  (∀ (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsAffineVariety k X], IsIso X.toSpecΓ ∧ _root_.IsReduced Γ(X, ⊤) ∧ RingHom.FiniteType ((X ↘ Spec (.of k)).appTop.hom)) ∧ (∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A], IsAffineVariety k (Spec (.of A))) := by
-- proof
  constructor
  ·
    intro X _ h
    exact ⟨h.toSpecΓ_isIso,
      main (k := k) (X := X),
      appTop_finiteType (k := k) (X := X)⟩
  ·
    intro A _ _ _ _
    infer_instance


-- created on 2026-10-23
-- updated on 2026-12-12
