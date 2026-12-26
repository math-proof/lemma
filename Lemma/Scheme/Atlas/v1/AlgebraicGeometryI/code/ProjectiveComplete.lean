module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open AlgebraicGeometry CategoryTheory Limits


/--
[proj_isProper](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ProjectiveComplete.lean)
-/
@[path]
private lemma main
  [CommRing A]
  [SetLike σ A]
  [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] [Algebra.FiniteType (𝒜 0) A] :
-- imply
  IsProper (Proj.toSpecZero 𝒜) :=
-- proof
  inferInstance

/--
[proj_isProper](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ProjectiveComplete.lean)
-/
public abbrev ProjectiveComplete.proj_isProper := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
