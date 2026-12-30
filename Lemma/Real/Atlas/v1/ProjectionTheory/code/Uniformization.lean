module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProjectionTheory.code.Uniformization
open Finset Real UniformSet
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isUniform_iff_uniformFrom_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/Uniformization.lean)
-/
@[path]
private lemma main
  {N m d : ℕ}
  {X : Finset (Fin d → ℕ)} :
-- imply
  IsUniform N m d X ↔ IsUniformFrom N m d 0 X :=
-- proof
  ⟨fun h j _ hj => h j hj, fun h j hj => h j (Nat.zero_le _) hj⟩


/--
[isUniform_iff_uniformFrom_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/Uniformization.lean)
-/
public abbrev UniformSet.isUniform_iff_uniformFrom_zero := @_root_.main



/--
[isUniformFrom_m](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/Uniformization.lean)
-/
@[path]
private lemma isUniformFrom_m_path
  {N m d : ℕ}
  {X : Finset (Fin d → ℕ)} :
-- imply
  IsUniformFrom N m d m X :=
-- proof
  fun _ hj hj' => absurd (Nat.lt_of_lt_of_le hj' hj) (lt_irrefl _)
-- Pigeon-hole bound: at any fixed scale `k`, the number of distinct
-- branching values `R_j` taken by the sub-cube counts across the cubes of `X`
-- is at most `2 d log(N)`. This is the loss factor that appears at each scale
-- in the Uniformization Lemma. 


-- created on 2026-10-23
-- updated on 2026-12-30