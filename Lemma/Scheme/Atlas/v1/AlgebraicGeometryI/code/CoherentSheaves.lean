module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.v1.Atlas.AlgebraicGeometryI.code.CoherentSheaves
open CoherentSheaves
open CategoryTheory Limits AlgebraicGeometry
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[noetherian_coherent_iff_fp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoherentSheaves.lean)
-/
@[path]
private lemma main
  {R : Type*}
  [CommRing R]
  [IsNoetherianRing R]
  {M : Type*}
  [AddCommGroup M]
  [Module R M] :
-- imply
  IsCoherentModule R M ↔ Module.FinitePresentation R M :=
-- proof
  (Module.finitePresentation_iff_finite R M).symm
universe u


/--
[noetherian_coherent_iff_fp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoherentSheaves.lean)
-/
public abbrev CoherentSheaves.noetherian_coherent_iff_fp := @_root_.main


/--
[lemma23_coherent_iff_fg_affine](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoherentSheaves.lean)
-/
@[path]
private lemma lemma23_coherent_iff_fg_affine_path
  {R : Type*}
  [CommRing R]
  {M : Type*}
  [AddCommGroup M]
  [Module R M] :
-- imply
  CoherentSpecFinitelyGenerated.IsLocallyFinitelyGenerated R M ↔ Module.Finite R M :=
-- proof
  CoherentSpecFinitelyGenerated.lemma23_coherent_tilde_iff_fg R M


/--
[lemma23_coherent_iff_fg_affine](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoherentSheaves.lean)
-/
public abbrev CoherentSheaves.lemma23_coherent_iff_fg_affine := @_root_.lemma23_coherent_iff_fg_affine_path


/--
[extension_of_sections](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CoherentSheaves.lean)
-/
@[path]
private lemma extension_of_sections_path
  [CommRing R]
  {f : R}
  [AddCommGroup M]
  [Module R M]
  {σ : LocalizedModule (Submonoid.powers f) M} :
-- imply
  ∃ (m : M) (s : Submonoid.powers f), σ = LocalizedModule.mk m s :=
-- proof
  LocalizedModule.induction_on (fun m s => ⟨m, s, rfl⟩) σ


-- created on 2026-10-23
-- updated on 2026-12-30