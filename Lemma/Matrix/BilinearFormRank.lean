module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.LinearAlgebra.BilinearFormRank
open LinearMap.BilinForm
open MathlibExt.LinearAlgebra.BilinearFormRankWanted
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/--
[bilinRank_toMatrix_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/BilinearFormRank.lean)
-/
@[path]
private lemma main {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
  [Fintype n₂] [DecidableEq n₂] (b₁ : Module.Basis n₁ K V) (b₂ : Module.Basis n₂ K V)
  (B : LinearMap.BilinForm K V) : (toMatrix b₂ B).rank ≤ (toMatrix b₁ B).rank := by
  rw [← toMatrix_mul_basis_toMatrix b₁ b₂ B]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)


/--
[bilinRank_toMatrix_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/BilinearFormRank.lean)
-/
public abbrev LinearMap.BilinForm.bilinRank_toMatrix_le := @_root_.main


/--
[rank_toMatrix_eq_rank_toMatrix](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/BilinearFormRank.lean)
-/
@[path]
private lemma rank_toMatrix_eq_rank_toMatrix_path
  [Field K] [AddCommGroup V] [Module K V] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {b₁ : Module.Basis n₁ K V}
  {b₂ : Module.Basis n₂ K V}
  {B : LinearMap.BilinForm K V} :
-- imply
  (toMatrix b₁ B).rank = (toMatrix b₂ B).rank := by
-- proof
  apply le_antisymm
  · exact main b₂ b₁ B
  · exact main b₁ b₂ B


/--
[rank_toMatrix_eq_rank_toMatrix](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/BilinearFormRank.lean)
-/
public abbrev LinearMap.BilinForm.rank_toMatrix_eq_rank_toMatrix := @_root_.rank_toMatrix_eq_rank_toMatrix_path


/--
[bilinFormRank_eq_matrix_rank](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/BilinearFormRank.lean)
-/
@[path]
private lemma bilinFormRank_eq_matrix_rank_path
  [Field K] [AddCommGroup V] [Module K V] [Fintype n] [DecidableEq n]
  {b : Module.Basis n K V}
  {B : LinearMap.BilinForm K V} :
-- imply
  bilinFormRank b B = (LinearMap.BilinForm.toMatrix b B).rank :=
-- proof
  rfl


/--
[bilinFormRank_eq_matrix_rank](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/BilinearFormRank.lean)
-/
public abbrev MathlibExt.LinearAlgebra.BilinearFormRankWanted.bilinFormRank_eq_matrix_rank := @_root_.bilinFormRank_eq_matrix_rank_path


/--
[bilinFormRank_basis_independent](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/BilinearFormRank.lean)
-/
@[path]
private lemma bilinFormRank_basis_independent_path
  [Field K] [AddCommGroup V] [Module K V] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {b₁ : Module.Basis n₁ K V}
  {b₂ : Module.Basis n₂ K V}
  {B : LinearMap.BilinForm K V} :
-- imply
  bilinFormRank b₁ B = (LinearMap.BilinForm.toMatrix b₂ B).rank := by
-- proof
  rw [bilinFormRank_eq_matrix_rank_path]
  exact rank_toMatrix_eq_rank_toMatrix_path b₁ b₂ B


-- created on 2026-10-20
-- updated on 2026-12-30