module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.Reflection.AffineWeylGroupConstruction
open Set AffineWeylGroupFullData
open scoped InnerProductSpace
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[affineHyperplane_ext](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
-- given
  (h0 h1 : AffineHyperplane E)
  (hn : h0.normal = h1.normal)
  (ho : h0.offset = h1.offset) :
-- imply
  h0 = h1 := by
-- proof
  cases h0; cases h1; simp_all


/--
[affineHyperplane_ext](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.affineHyperplane_ext := @_root_.main



/--
[locallyFinite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma locallyFinite_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E} :
-- imply
  d.affineArr.IsLocallyFinite := by
-- proof
  intro x
  refine ⟨1, one_pos, ?_⟩
  have hS_fin : Set.Finite (⋃ α ∈ d.roots,
    ⋃ k ∈ {k : ℤ | |↑k - ⟪α, x⟫_ℝ| < ‖α‖ + 1},
      ({⟨α, ↑k, d.roots_ne_zero α ‹_›⟩} : Set (AffineHyperplane E))) := by
    apply Set.Finite.biUnion' d.roots_finite
    intro α hα
    apply Set.Finite.biUnion
    · apply Set.Finite.subset (Set.finite_Icc
      (⌊⟪α, x⟫_ℝ - (‖α‖ + 1)⌋)
      (⌈⟪α, x⟫_ℝ + (‖α‖ + 1)⌉))
      intro k hk
      simp only [Set.mem_ofPred_eq] at hk
      simp only [Set.mem_Icc]
      have hk_abs := abs_sub_lt_iff.mp hk
      exact ⟨Int.floor_le_iff.mpr (by push_cast; linarith [hk_abs.2]),
        Int.le_ceil_iff.mpr (by push_cast; linarith [hk_abs.1])⟩
    · intro _ _; exact Set.finite_singleton _
  apply hS_fin.subset
  intro η ⟨hη_arr, hη_meet⟩
  obtain ⟨y, hy_ball, hy_carrier⟩ := hη_meet
  obtain ⟨α, hα, k, hα_eq, hk_eq⟩ := hη_arr
  simp only [AffineHyperplane.carrier, Set.mem_ofPred_eq] at hy_carrier
  rw [Metric.mem_ball] at hy_ball
  have h_cs : |⟪α, y - x⟫_ℝ| ≤ ‖α‖ * ‖y - x‖ := abs_real_inner_le_norm α (y - x)
  have h_dist : ‖y - x‖ < 1 := by rwa [← dist_eq_norm]
  have h_bound : |↑k - ⟪α, x⟫_ℝ| < ‖α‖ + 1 := by
    have h1 : ⟪η.normal, y⟫_ℝ = η.offset := hy_carrier
    rw [hα_eq] at h1
    calc |↑k - ⟪α, x⟫_ℝ|
      = |⟪α, y⟫_ℝ - ⟪α, x⟫_ℝ| := by congr 1; linarith [h1, hk_eq]
      _ = |⟪α, y - x⟫_ℝ| := by rw [inner_sub_right]
      _ ≤ ‖α‖ * ‖y - x‖ := h_cs
      _ < ‖α‖ * 1 := by
        obtain h0 | h0 := eq_or_lt_of_le (norm_nonneg α)
        · exact absurd (norm_eq_zero.mp h0.symm) (d.roots_ne_zero α hα)
        · exact mul_lt_mul_of_pos_left h_dist h0
      _ ≤ ‖α‖ + 1 := by linarith [norm_nonneg α]
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact ⟨α, hα, k, h_bound, main _ _ hα_eq (by linarith [hk_eq])⟩


/--
[locallyFinite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.locallyFinite := @_root_.locallyFinite_path



/--
[stable_corootLattice](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma stable_corootLattice_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E} :
-- imply
  ∀ v ∈ d.corootLattice, ∀ η ∈ d.affineArr.hyperplanes, ∃ η' ∈ d.affineArr.hyperplanes, η'.normal = η.normal ∧ ∀ x : E, x ∈ η'.carrier ↔ (x - v) ∈ η.carrier := by
-- proof
  intro v hv η hη
  obtain ⟨α, hα, k, hα_eq, hk_eq⟩ := hη
  obtain ⟨m, hm⟩ := d.corootLattice_int α hα v hv
  refine ⟨⟨α, ↑(k + m), d.roots_ne_zero α hα⟩, ⟨α, hα, k + m, rfl, rfl⟩, ?_, ?_⟩
  · exact hα_eq.symm
  · intro x
    simp only [AffineHyperplane.carrier, Set.mem_ofPred_eq]
    rw [hα_eq, hk_eq, inner_sub_right, real_inner_comm v α]
    constructor
    · intro h; push_cast at h; linarith
    · intro h; push_cast; linarith


/--
[stable_corootLattice](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.stable_corootLattice := @_root_.stable_corootLattice_path



/--
[stable_weylGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma stable_weylGroup_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E} :
-- imply
  ∀ w ∈ d.weylGroup, ∀ η ∈ d.affineArr.hyperplanes, ∃ η' ∈ d.affineArr.hyperplanes, η'.normal = (w : E ≃ₗᵢ[ℝ] E) η.normal ∧ η'.offset = η.offset := by
-- proof
  intro w hw η hη
  obtain ⟨α, hα, k, hα_eq, hk_eq⟩ := hη
  refine ⟨⟨(w : E ≃ₗᵢ[ℝ] E) α, ↑k, ?_⟩, ?_, ?_, ?_⟩
  · intro h; exact d.roots_ne_zero α hα ((w : E ≃ₗᵢ[ℝ] E).injective (by simp [h]))
  · exact ⟨(w : E ≃ₗᵢ[ℝ] E) α, d.weylGroup_stable_roots w hw α hα, k, rfl, rfl⟩
  · rw [hα_eq]
  · rw [hk_eq]


/--
[stable_weylGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.stable_weylGroup := @_root_.stable_weylGroup_path



/--
[affineRefl_eq_translation_comp_linearRefl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma affineRefl_eq_translation_comp_linearRefl_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E}
  {α : E}
  {k : ℤ}
  {v : E}
-- given
  (hα : α ∈ d.roots) :
-- imply
  d.affineReflFun α k v = d.linearReflFun α v + (k : ℝ) • d.coroot α := by
-- proof
  simp only [affineReflFun, linearReflFun, sub_smul]
  abel


/--
[affineRefl_eq_translation_comp_linearRefl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.affineRefl_eq_translation_comp_linearRefl := @_root_.affineRefl_eq_translation_comp_linearRefl_path



/--
[translation_coroot_eq_comp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma translation_coroot_eq_comp_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E}
  {α : E}
  {v : E}
-- given
  (hα : α ∈ d.roots) :
-- imply
  v + d.coroot α = d.affineReflFun α 1 (d.linearReflFun α v) := by
-- proof
  simp only [affineReflFun, linearReflFun]
  have h_inner : ⟪α, d.coroot α⟫_ℝ = 2 := by
    rw [d.coroot_def α hα, inner_smul_right, div_mul_cancel₀]
    exact (inner_self_ne_zero.mpr (d.roots_ne_zero α hα))
  simp only [inner_sub_right, inner_smul_right, h_inner]
  push_cast
  module


/--
[translation_coroot_eq_comp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.translation_coroot_eq_comp := @_root_.translation_coroot_eq_comp_path



/--
[semidirect_product_affineWeylGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma semidirect_product_affineWeylGroup_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E} :
-- imply
  ∀ α ∈ d.roots, ∀ k : ℤ, ∀ v : E, ∃ (t : E), t ∈ d.corootLattice ∧ d.affineReflFun α k v = d.linearReflFun α v + t := by
-- proof
  intro α hα k v
  refine ⟨(k : ℝ) • d.coroot α, ?_, ?_⟩
  ·
    have hcr_mem := d.coroot_mem_lattice α hα
    have hzsmul : (k : ℤ) • d.coroot α ∈ d.corootLattice :=
      d.corootLattice.zsmul_mem hcr_mem k
    convert hzsmul using 1
    exact Int.cast_smul_eq_zsmul ℝ k (d.coroot α)
  · exact d.affineRefl_eq_translation_comp_linearRefl hα


/--
[semidirect_product_affineWeylGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.semidirect_product_affineWeylGroup := @_root_.semidirect_product_affineWeylGroup_path



/--
[linear_inter_translation_trivial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma linear_inter_translation_trivial_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  (w : E ≃ₗᵢ[ℝ] E)
  (t : E)
-- given
  (h : ∀ v : E, w v = v + t) :
-- imply
  t = 0 ∧ w = 1 := by
-- proof
  have h0 : w 0 = 0 + t := h 0
  have hw0 : w 0 = 0 := map_zero w
  rw [hw0, zero_add] at h0
  constructor
  · exact h0.symm
  · ext v
    have hv := h v
    rw [← h0] at hv
    simp only [LinearIsometryEquiv.coe_one, id_eq]
    simp only [add_zero] at hv
    exact hv


/--
[linear_inter_translation_trivial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.linear_inter_translation_trivial := @_root_.linear_inter_translation_trivial_path



/--
[weylGroup_normalizes_lattice](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma weylGroup_normalizes_lattice_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E} :
-- imply
  ∀ w ∈ d.weylGroup, ∀ v ∈ d.corootLattice, (w : E ≃ₗᵢ[ℝ] E) v ∈ d.corootLattice :=
-- proof
  d.weylGroup_stable_corootLattice


/--
[weylGroup_normalizes_lattice](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.weylGroup_normalizes_lattice := @_root_.weylGroup_normalizes_lattice_path



/--
[reflection_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma reflection_involutive_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [CompleteSpace E]
  [FiniteDimensional ℝ E]
  {η : AffineHyperplane E} :
-- imply
  η.reflectionMap * η.reflectionMap = 1 := by
-- proof
  ext x
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, AffineIsometryEquiv.coe_one, id_eq]
  exact EuclideanGeometry.reflection_reflection η.toAffineSubspace x


/--
[reflection_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.reflection_involutive := @_root_.reflection_involutive_path



/--
[linearRefl_eq_affineRefl_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma linearRefl_eq_affineRefl_zero_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E}
  {α : E}
  {v : E} :
-- imply
  d.linearReflFun α v = d.affineReflFun α 0 v := by
-- proof
  simp only [linearReflFun, affineReflFun, Int.cast_zero, sub_zero]


/--
[linearRefl_eq_affineRefl_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.linearRefl_eq_affineRefl_zero := @_root_.linearRefl_eq_affineRefl_zero_path



/--
[affineReflFun_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma affineReflFun_involutive_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E}
  {α : E}
  {k : ℤ}
  {v : E}
-- given
  (hα : α ∈ d.roots) :
-- imply
  d.affineReflFun α k (d.affineReflFun α k v) = v := by
-- proof
  simp only [affineReflFun]
  have h_inner : ⟪α, d.coroot α⟫_ℝ = 2 := by
    rw [d.coroot_def α hα, inner_smul_right, div_mul_cancel₀]
    exact (inner_self_ne_zero.mpr (d.roots_ne_zero α hα))
  simp only [inner_sub_right, inner_smul_right, h_inner]
  push_cast
  module


/--
[affineReflFun_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.affineReflFun_involutive := @_root_.affineReflFun_involutive_path



/--
[affineReflFun_fixed_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma affineReflFun_fixed_iff_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E}
  {α : E}
  {k : ℤ}
  {v : E}
-- given
  (hα : α ∈ d.roots) :
-- imply
  d.affineReflFun α k v = v ↔ ⟪α, v⟫_ℝ = ↑k := by
-- proof
  simp only [affineReflFun]
  constructor
  · intro h
    have h1 : (⟪α, v⟫_ℝ - ↑k) • d.coroot α = 0 := by
      have h2 : v - (⟪α, v⟫_ℝ - ↑k) • d.coroot α - v = 0 := by rw [h, sub_self]
      rwa [sub_right_comm, sub_self, zero_sub, neg_eq_zero] at h2
    have hcr_ne : d.coroot α ≠ 0 := by
      rw [d.coroot_def α hα]
      intro hc
      obtain h1 | h1 := smul_eq_zero.mp hc
      · exact div_ne_zero two_ne_zero (inner_self_ne_zero.mpr (d.roots_ne_zero α hα)) h1
      · exact d.roots_ne_zero α hα h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hcr_ne)
  · intro h
    simp [h, sub_self, zero_smul, sub_zero]


/--
[affineReflFun_fixed_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.affineReflFun_fixed_iff := @_root_.affineReflFun_fixed_iff_path



/--
[affineWeylGroup_uniqueDecomposition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma affineWeylGroup_uniqueDecomposition_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {w₁ w₂ : E ≃ₗᵢ[ℝ] E}
  {t₁ t₂ : E}
-- given
  (h : ∀ v : E, w₁ v + t₁ = w₂ v + t₂) :
-- imply
  w₁ = w₂ ∧ t₁ = t₂ := by
-- proof
  have h0 : ∀ v : E, (w₂.symm.trans w₁) v = v + (t₂ - t₁) := by
    intro v
    have hv := h (w₂.symm v)
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] at hv ⊢
    have : w₁ (w₂.symm v) + t₁ + (-t₁) = v + t₂ + (-t₁) := congr_arg (· + (-t₁)) hv
    simp only [add_neg_cancel_right] at this
    rw [this]; abel
  have key := linear_inter_translation_trivial_path (w₂.symm.trans w₁) (t₂ - t₁) h0
  constructor
  ·
    have hw : w₂.symm.trans w₁ = 1 := key.2
    ext v
    have hv := LinearIsometryEquiv.ext_iff.mp hw (w₂ v)
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.coe_one, id_eq] at hv
    exact hv
  ·
    have ht : t₂ - t₁ = 0 := key.1
    exact (sub_eq_zero.mp ht).symm


/--
[affineWeylGroup_uniqueDecomposition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.affineWeylGroup_uniqueDecomposition := @_root_.affineWeylGroup_uniqueDecomposition_path



/--
[corootTranslation_eq_comp_affineRefls](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma corootTranslation_eq_comp_affineRefls_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E}
  {α : E}
-- given
  (hα : α ∈ d.roots) :
-- imply
  ∀ v : E, v + d.coroot α = d.affineReflFun α 1 (d.affineReflFun α 0 v) := by
-- proof
  intro v
  rw [← d.linearRefl_eq_affineRefl_zero]
  exact d.translation_coroot_eq_comp hα


/--
[corootTranslation_eq_comp_affineRefls](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.corootTranslation_eq_comp_affineRefls := @_root_.corootTranslation_eq_comp_affineRefls_path



/--
[neg_corootTranslation_eq_comp_affineRefls](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma neg_corootTranslation_eq_comp_affineRefls_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E}
  {α : E}
-- given
  (hα : α ∈ d.roots) :
-- imply
  ∀ v : E, v - d.coroot α = d.affineReflFun α (-1) (d.affineReflFun α 0 v) := by
-- proof
  intro v
  rw [← d.linearRefl_eq_affineRefl_zero]
  simp only [affineReflFun, linearReflFun]
  have h_inner : ⟪α, d.coroot α⟫_ℝ = 2 := by
    rw [d.coroot_def α hα, inner_smul_right, div_mul_cancel₀]
    exact (inner_self_ne_zero.mpr (d.roots_ne_zero α hα))
  simp only [inner_sub_right, inner_smul_right, h_inner]
  push_cast
  module


/--
[neg_corootTranslation_eq_comp_affineRefls](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.neg_corootTranslation_eq_comp_affineRefls := @_root_.neg_corootTranslation_eq_comp_affineRefls_path



/--
[reflections_generate_affineWeylGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma reflections_generate_affineWeylGroup_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E} :
-- imply
  (∀ α ∈ d.roots, ∀ v : E, d.linearReflFun α v = d.affineReflFun α 0 v) ∧ (∀ α ∈ d.roots, ∀ v : E, v + d.coroot α = d.affineReflFun α 1 (d.affineReflFun α 0 v)) ∧ (∀ α ∈ d.roots, ∀ v : E, v - d.coroot α = d.affineReflFun α (-1) (d.affineReflFun α 0 v)) ∧ (∀ α ∈ d.roots, ∀ k : ℤ, ∀ v : E, d.affineReflFun α k v = d.linearReflFun α v + (k : ℝ) • d.coroot α) := by
-- proof
  exact ⟨
    fun α _ v => d.linearRefl_eq_affineRefl_zero (α := α) (v := v),
    fun α hα v => d.corootTranslation_eq_comp_affineRefls hα v,
    fun α hα v => d.neg_corootTranslation_eq_comp_affineRefls hα v,
    fun α hα k v => d.affineRefl_eq_translation_comp_linearRefl (k := k) (v := v) hα⟩


/--
[reflections_generate_affineWeylGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.reflections_generate_affineWeylGroup := @_root_.reflections_generate_affineWeylGroup_path



/--
[proposition_locallyFinite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma proposition_locallyFinite_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E} :
-- imply
  d.affineArr.IsLocallyFinite :=
-- proof
  d.locallyFinite


/--
[proposition_locallyFinite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.proposition_locallyFinite := @_root_.proposition_locallyFinite_path



/--
[proposition_semidirectProduct](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma proposition_semidirectProduct_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E} :
-- imply
  (∀ α ∈ d.roots, ∀ k : ℤ, ∀ v : E, ∃ (t : E), t ∈ d.corootLattice ∧ d.affineReflFun α k v = d.linearReflFun α v + t) ∧ (∀ w ∈ d.weylGroup, ∀ v ∈ d.corootLattice, (w : E ≃ₗᵢ[ℝ] E) v ∈ d.corootLattice) ∧ (∀ (w : E ≃ₗᵢ[ℝ] E) (t : E), (∀ v : E, w v = v + t) → t = 0 ∧ w = 1) :=
-- proof
  ⟨d.semidirect_product_affineWeylGroup,
    d.weylGroup_normalizes_lattice,
    linear_inter_translation_trivial_path⟩


/--
[proposition_semidirectProduct](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
public abbrev AffineWeylGroupFullData.proposition_semidirectProduct := @_root_.proposition_semidirectProduct_path



/--
[proposition_stable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineWeylGroupConstruction.lean)
-/
@[path]
private lemma proposition_stable_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {d : AffineWeylGroupFullData E} :
-- imply
  (∀ v ∈ d.corootLattice, ∀ η ∈ d.affineArr.hyperplanes, ∃ η' ∈ d.affineArr.hyperplanes, η'.normal = η.normal ∧ ∀ x : E, x ∈ η'.carrier ↔ (x - v) ∈ η.carrier) ∧ (∀ w ∈ d.weylGroup, ∀ η ∈ d.affineArr.hyperplanes, ∃ η' ∈ d.affineArr.hyperplanes, η'.normal = (w : E ≃ₗᵢ[ℝ] E) η.normal ∧ η'.offset = η.offset) :=
-- proof
  ⟨d.stable_corootLattice, d.stable_weylGroup⟩


-- created on 2026-10-23
-- updated on 2026-12-30