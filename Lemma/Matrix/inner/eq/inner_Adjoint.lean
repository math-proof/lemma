module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraNotes.code.AdjointOperators
open AdjointOperators
open scoped InnerProductSpace ComplexConjugate
open LinearMap Submodule
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[adjoint_inner_right_property](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/AdjointOperators.lean)
-/
@[path]
private lemma main
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
  {T : E →ₗ[𝕜] E}
  {v w : E} :
-- imply
  @inner 𝕜 _ _ (T v) w = @inner 𝕜 _ _ v (LinearMap.adjoint T w) :=
-- proof
  (LinearMap.adjoint_inner_right T v w).symm


/--
[adjoint_inner_right_property](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/AdjointOperators.lean)
-/
public abbrev AdjointOperators.adjoint_inner_right_property := @_root_.main



/--
[adjoint_maps_orthogonal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/AdjointOperators.lean)
-/
@[path]
private lemma adjoint_maps_orthogonal_path
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
  {T : E →ₗ[𝕜] E}
  {W : Submodule 𝕜 E}
-- given
  (hW : ∀ w ∈ W, T w ∈ W) :
-- imply
  ∀ u ∈ Wᗮ, LinearMap.adjoint T u ∈ Wᗮ := by
-- proof
  intro u hu
  rw [Submodule.mem_orthogonal'] at hu ⊢
  intro w hw
  rw [LinearMap.adjoint_inner_left]
  exact hu (T w) (hW w hw)


/--
[adjoint_maps_orthogonal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/AdjointOperators.lean)
-/
public abbrev AdjointOperators.adjoint_maps_orthogonal := @_root_.adjoint_maps_orthogonal_path



/--
[norm_apply_eq_norm_adjoint_of_normal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/AdjointOperators.lean)
-/
@[path]
private lemma norm_apply_eq_norm_adjoint_of_normal_path
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
  {T : E →ₗ[𝕜] E}
  {v : E}
-- given
  (hN : T ∘ₗ LinearMap.adjoint T = LinearMap.adjoint T ∘ₗ T) :
-- imply
  ‖T v‖ = ‖LinearMap.adjoint T v‖ := by
-- proof
  have key : ⟪T v, T v⟫_𝕜 = ⟪LinearMap.adjoint T v, LinearMap.adjoint T v⟫_𝕜 := by
    rw [← LinearMap.adjoint_inner_left T v (T v)]
    rw [show (LinearMap.adjoint T) (T v) = (LinearMap.adjoint T ∘ₗ T) v from rfl, ← hN,
      show (T ∘ₗ LinearMap.adjoint T) v = T (LinearMap.adjoint T v) from rfl]
    rw [← LinearMap.adjoint_inner_right T (LinearMap.adjoint T v) v]
  have h1 : (‖T v‖ ^ 2 : ℝ) = ‖LinearMap.adjoint T v‖ ^ 2 := by
    have h := congr_arg RCLike.re key
    rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), inner_self_eq_norm_sq_to_K (𝕜 := 𝕜)] at h
    simpa using h
  nlinarith [norm_nonneg (T v), norm_nonneg (LinearMap.adjoint T v),
    sq_nonneg (‖T v‖ - ‖LinearMap.adjoint T v‖)]



set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in


/--
[norm_apply_eq_norm_adjoint_of_normal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/AdjointOperators.lean)
-/
public abbrev AdjointOperators.norm_apply_eq_norm_adjoint_of_normal := @_root_.norm_apply_eq_norm_adjoint_of_normal_path
/--
[normal_adjoint_eigenvalue](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/AdjointOperators.lean)
-/
@[path]
private lemma normal_adjoint_eigenvalue_path
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]
  {T : E →ₗ[𝕜] E}
  {v : E}
  {μ : 𝕜}
-- given
  (hN : T ∘ₗ LinearMap.adjoint T = LinearMap.adjoint T ∘ₗ T)
  (hv : T v = μ • v) :
-- imply
  LinearMap.adjoint T v =
    ((RCLike.re μ : 𝕜) - (RCLike.im μ : 𝕜) * RCLike.I) • v := by
-- proof
  letI : StarRing 𝕜 := RCLike.toStarRing
  rw [← RCLike.conj_eq_re_sub_im μ]
  set S := T - μ • LinearMap.id with hS_def
  have hSv : S v = 0 := by
    simp only [hS_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hv, sub_self]
  have hSadj : LinearMap.adjoint S =
      LinearMap.adjoint T - (conj μ) • (LinearMap.id : E →ₗ[𝕜] E) := by
    apply LinearMap.ext
    intro x
    apply ext_inner_left 𝕜
    intro y
    let W : E →ₗ[𝕜] E :=
      LinearMap.adjoint T - (conj μ) • (LinearMap.id : E →ₗ[𝕜] E)
    have hL : ⟪y, LinearMap.adjoint S x⟫_𝕜 = ⟪T y, x⟫_𝕜 - conj μ * ⟪y, x⟫_𝕜 := by
      rw [LinearMap.adjoint_inner_right, hS_def, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, inner_sub_left, inner_smul_left, starRingEnd_apply]
    have hR : ⟪y, W x⟫_𝕜 = ⟪T y, x⟫_𝕜 - conj μ * ⟪y, x⟫_𝕜 := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
        LinearMap.adjoint_inner_right, inner_smul_right]
    change ⟪y, LinearMap.adjoint S x⟫_𝕜 = ⟪y, W x⟫_𝕜
    rw [hL, hR]
  have hS_normal : S ∘ₗ LinearMap.adjoint S = LinearMap.adjoint S ∘ₗ S := by
    rw [hS_def, hSadj]
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_smul]
    have h : T (LinearMap.adjoint T x) = LinearMap.adjoint T (T x) :=
      LinearMap.ext_iff.mp hN x
    rw [h]
    simp only [smul_sub, smul_smul, mul_comm μ (conj μ)]
    abel
  have hSadj_v : LinearMap.adjoint S v = 0 := by
    have h_norm := norm_apply_eq_norm_adjoint_of_normal_path (v := v) hS_normal
    rw [hSv, norm_zero] at h_norm
    exact norm_eq_zero.mp h_norm.symm
  rw [hSadj] at hSadj_v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hSadj_v
  exact sub_eq_zero.mp hSadj_v


-- created on 2026-10-23
-- updated on 2026-12-30