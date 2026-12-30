module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.QCohAffineEquivalence.Part2
open CategoryTheory AlgebraicGeometry Proposition18
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[tilde_isQuasicoherent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohAffineEquivalence.lean)
-/
@[path]
private lemma main
  {R : CommRingCat.{u}}
  {M : ModuleCat.{u} R} :
-- imply
  (tilde M).IsQuasicoherent :=
-- proof
  inferInstance


/--
[tilde_isQuasicoherent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohAffineEquivalence.lean)
-/
public abbrev Proposition18.tilde_isQuasicoherent := @_root_.main


/--
[isQuasicoherent_of_mem_essImage_tilde](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohAffineEquivalence.lean)
-/
@[path]
private lemma isQuasicoherent_of_mem_essImage_tilde_path
  {R : CommRingCat.{u}}
  {ℱ : (Spec R).Modules}
-- given
  (h : (tilde.functor R).essImage ℱ) :
-- imply
  ℱ.IsQuasicoherent := by
-- proof
  rw [← isIso_fromTildeΓ_iff] at h
  haveI := h
  exact ((presentationTilde.{u} (moduleSpecΓFunctor.obj ℱ)
    Set.univ (by simp) _ (Submodule.span_eq _)).of_isIso ℱ.fromTildeΓ).isQuasicoherent


-- created on 2026-10-23
-- updated on 2026-12-30