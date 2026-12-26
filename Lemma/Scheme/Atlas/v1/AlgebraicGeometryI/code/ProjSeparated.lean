module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open AlgebraicGeometry


/--
[lemma18_proj_isSeparated](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ProjSeparated.lean)
-/
@[path]
private lemma main
  [CommRing A]
  [SetLike σ A]
  [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] :
-- imply
  IsSeparated (Proj.toSpecZero 𝒜) :=
-- proof
  Proj.isSeparated 𝒜

/--
[lemma18_proj_isSeparated](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ProjSeparated.lean)
-/
public abbrev lemma18_proj_isSeparated := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-25
