module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.ProjectiveDefinitions
open AlgebraicGeometry CategoryTheory ProjectiveDefinitions


/--
[ProjectiveSpace.isSeparated](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ProjectiveDefinitions.lean)
-/
@[path]
private lemma main
  {k : Type u} [CommRing k]
  {n : ℕ} :
-- imply
  Scheme.IsSeparated (ProjectiveSpace k n) := by
-- proof
  unfold ProjectiveSpace
  infer_instance

/--
[IsProjectiveVariety.isQuasiProjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ProjectiveDefinitions.lean)
-/
@[path]
private lemma isProjectiveVariety_isQuasiProjective_aux
  {k : Type u} [CommRing k]
  {X : Scheme}
-- given
  (h : IsProjectiveVariety k X) :
-- imply
  IsQuasiProjectiveVariety k X := by
-- proof
  obtain ⟨n, ι, hι⟩ := h
  exact ⟨n, X, ι, hι, 𝟙 X, inferInstance⟩

/--
[projectiveSpace_isProjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ProjectiveDefinitions.lean)
-/
@[path]
private lemma projectiveSpace_isProjective_aux
  {k : Type u} [CommRing k]
  {n : ℕ} :
-- imply
  IsProjectiveVariety k (ProjectiveSpace k n) :=
-- proof
  ⟨n, 𝟙 _, inferInstance⟩

/--
[projectiveSpace_isQuasiProjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ProjectiveDefinitions.lean)
-/
@[path]
private lemma projectiveSpace_isQuasiProjective_aux
  {k : Type u} [CommRing k]
  {n : ℕ} :
-- imply
  IsQuasiProjectiveVariety k (ProjectiveSpace k n) :=
-- proof
  (isProjectiveVariety_isQuasiProjective_aux (projectiveSpace_isProjective_aux (k := k) (n := n)))

/--
[IsProjectiveVariety.of_closedImmersion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ProjectiveDefinitions.lean)
-/
@[path]
private lemma isProjectiveVariety_of_closedImmersion_aux
  {k : Type u} [CommRing k]
  {X Y : Scheme}
  {ι : X ⟶ Y} [IsClosedImmersion ι]
-- given
  (hY : IsProjectiveVariety k Y) :
-- imply
  IsProjectiveVariety k X := by
-- proof
  obtain ⟨n, j, hj⟩ := hY
  exact ⟨n, ι ≫ j, inferInstance⟩

/--
[IsQuasiProjectiveVariety.of_openImmersion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ProjectiveDefinitions.lean)
-/
@[path]
private lemma isQuasiProjectiveVariety_of_openImmersion_aux
  {k : Type u} [CommRing k]
  {X Y : Scheme}
  {j : X ⟶ Y} [IsOpenImmersion j]
-- given
  (hY : IsQuasiProjectiveVariety k Y) :
-- imply
  IsQuasiProjectiveVariety k X := by
-- proof
  obtain ⟨n, Z, ι, hι, f, hf⟩ := hY
  exact ⟨n, Z, ι, hι, j ≫ f, inferInstance⟩


-- created on 2026-10-23
-- updated on 2026-12-05
