module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.TwistingSheaves
open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[twistingSheaf_eq_tildeProj_shift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TwistingSheaves.lean)
-/
@[path]
private lemma main
  {A : Type u}
  [CommRing A]
  {σ : Type u}
  [SetLike σ A]
  {d : ℤ} :
-- imply
  twistingSheaf 𝒜 d = tildeProj 𝒜 (GrMod.shift 𝒜 d) :=
-- proof
  rfl


/--
[twistingSheaf_eq_tildeProj_shift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TwistingSheaves.lean)
-/
public abbrev twistingSheaf_eq_tildeProj_shift := @_root_.main

/--
[cor18_coherent_quotient_of_twistingSheaf](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TwistingSheaves.lean)
-/
@[path]
private lemma cor18_coherent_quotient_of_twistingSheaf_path
  {A : Type u}
  [CommRing A]
  {σ : Type u}
  [SetLike σ A]
  {ℱ : (Proj 𝒜).Modules}
-- given
  (hcoh : IsCoherentSheaf ℱ) :
-- imply
  ∃ (d : ℕ) (k : ℕ), ∃ (φ : tildeProj 𝒜 ((GrMod.shift 𝒜 (-↑d)).directSumCopies k) ⟶ ℱ), Epi φ :=
-- proof
  coherent_sheaf_quotient_of_twisted_structure_sheaf 𝒜 ℱ hcoh


-- created on 2026-10-23
-- updated on 2026-12-30