module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
open DifferentialFormSpace
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[pullback_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticManifolds.lean)
-/
@[path]
private lemma main
  {Ω₁ : ℕ → Type*}
  {Ω₂ : ℕ → Type*}
  [inst₁ : DifferentialFormSpace Ω₁ VF₁]
  [inst₂ : DifferentialFormSpace Ω₂ VF₂]
  {φ : DFSMorphism Ω₁ VF₁ Ω₂ VF₂}
  {p : ℕ}
  {α : Ω₂ p} :
-- imply
  φ.pullback (-α) = -(φ.pullback α) := by
-- proof
  have h := φ.pullback_smul (-1 : ℝ) α
  simp only [neg_smul, one_smul] at h
  exact h


/--
[pullback_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticManifolds.lean)
-/
public abbrev pullback_neg := @_root_.main

/--
[pullback_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticManifolds.lean)
-/
@[path]
private lemma pullback_sub_path
  {Ω₁ : ℕ → Type*}
  {Ω₂ : ℕ → Type*}
  [inst₁ : DifferentialFormSpace Ω₁ VF₁]
  [inst₂ : DifferentialFormSpace Ω₂ VF₂]
  {φ : DFSMorphism Ω₁ VF₁ Ω₂ VF₂}
  {p : ℕ}
  {α β : Ω₂ p} :
-- imply
  φ.pullback (α - β) = φ.pullback α - φ.pullback β := by
-- proof
  rw [sub_eq_add_neg, φ.pullback_add, main, ← sub_eq_add_neg]


/--
[pullback_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticManifolds.lean)
-/
public abbrev pullback_sub := @_root_.pullback_sub_path

/--
[graph_lagrangian_of_symplectomorphism](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticManifolds.lean)
-/
@[path]
private lemma graph_lagrangian_of_symplectomorphism_path
  {Ω₁ : ℕ → Type*}
  {Ω₂ : ℕ → Type*}
  {Ω_P : ℕ → Type*}
  [inst₁ : DifferentialFormSpace Ω₁ VF₁]
  [inst₂ : DifferentialFormSpace Ω₂ VF₂]
  [inst_P : DifferentialFormSpace Ω_P VF_P]
  {S₁ : SymplecticManifold Ω₁ VF₁}
  {S₂ : SymplecticManifold Ω₂ VF₂}
  {G : GraphSetup Ω₁ VF₁ Ω₂ VF₂ Ω_P VF_P S₁ S₂}
-- given
  (hφ : G.φ.pullback S₂.ω = S₁.ω) :
-- imply
  G.γ.pullback (G.π₁.pullback S₁.ω - G.π₂.pullback S₂.ω) = (0 : Ω₁ 2) := by
-- proof
  rw [pullback_sub_path (inst₂ := inst_P), G.γ_π₁, G.γ_π₂, hφ, sub_self]


/--
[graph_lagrangian_of_symplectomorphism](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticManifolds.lean)
-/
public abbrev graph_lagrangian_of_symplectomorphism := @_root_.graph_lagrangian_of_symplectomorphism_path

/--
[symplectomorphism_of_graph_lagrangian](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticManifolds.lean)
-/
@[path]
private lemma symplectomorphism_of_graph_lagrangian_path
  {Ω₁ : ℕ → Type*}
  {Ω₂ : ℕ → Type*}
  {Ω_P : ℕ → Type*}
  [inst₁ : DifferentialFormSpace Ω₁ VF₁]
  [inst₂ : DifferentialFormSpace Ω₂ VF₂]
  [inst_P : DifferentialFormSpace Ω_P VF_P]
  {S₁ : SymplecticManifold Ω₁ VF₁}
  {S₂ : SymplecticManifold Ω₂ VF₂}
  {G : GraphSetup Ω₁ VF₁ Ω₂ VF₂ Ω_P VF_P S₁ S₂}
-- given
  (hLag : G.γ.pullback (G.π₁.pullback S₁.ω - G.π₂.pullback S₂.ω) = (0 : Ω₁ 2)) :
-- imply
  G.φ.pullback S₂.ω = S₁.ω := by
-- proof
  rw [pullback_sub_path (inst₂ := inst_P), G.γ_π₁, G.γ_π₂] at hLag
  exact (sub_eq_zero.mp hLag).symm


-- created on 2026-10-23
-- updated on 2026-12-30