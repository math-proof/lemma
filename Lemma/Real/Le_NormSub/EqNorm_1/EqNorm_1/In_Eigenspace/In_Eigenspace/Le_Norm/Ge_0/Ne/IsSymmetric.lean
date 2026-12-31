import Mathlib
import Initialize.Tactic.Attr.Basic
open Module.End ContinuousLinearMap


noncomputable def highPart
  {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
  (T : E →L[𝕜] E) (r : ℝ) : Submodule 𝕜 E :=
  ⨆ (μ : 𝕜) (_ : r ≤ ‖μ‖), eigenspace (T : Module.End 𝕜 E) μ

private lemma le_norm_sub_of_mem_eigenspace
  {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
  {T : E →L[𝕜] E} (h₀ : (T : E →ₗ[𝕜] E).IsSymmetric)
  {μ ν : 𝕜} (h₁ : μ ≠ ν) {r : ℝ} (h₂ : r ≥ 0) (h₃ : r ≤ ‖μ‖)
  {e e' : E} (h₄ : e ∈ eigenspace (T : Module.End 𝕜 E) μ) (h₅ : e' ∈ eigenspace (T : Module.End 𝕜 E) ν)
  (h₆ : ‖e‖ = 1) (h₇ : ‖e'‖ = 1) : r ≤ ‖T e - T e'‖ := by
  have h0 : inner 𝕜 e e' = 0 := h₀.orthogonalFamily_eigenspaces h₁ ⟨e, h₄⟩ ⟨e', h₅⟩
  have horth : inner 𝕜 (μ • e) (ν • e') = 0 := by
    rw [inner_smul_left, inner_smul_right, h0]; simp
  have hTe : T e = μ • e := mem_eigenspace_iff.mp h₄
  have hTe' : T e' = ν • e' := mem_eigenspace_iff.mp h₅
  rw [hTe, hTe']
  have hpy : ‖μ • e - ν • e'‖ * ‖μ • e - ν • e'‖ = ‖μ • e‖ * ‖μ • e‖ + ‖ν • e'‖ * ‖ν • e'‖ := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) (μ • e) (-(ν • e'))
      (by rw [inner_neg_right, horth, neg_zero])
    rwa [← sub_eq_add_neg, norm_neg] at this
  rw [norm_smul, norm_smul, h₆, h₇, mul_one, mul_one] at hpy
  have h1 : r * r ≤ ‖μ • e - ν • e'‖ * ‖μ • e - ν • e'‖ := by
    rw [hpy]; nlinarith [norm_nonneg μ, norm_nonneg ν]
  nlinarith [norm_nonneg (μ • e - ν • e'), h1]

private lemma finite_setOf_hasEigenvalue_le_norm
  {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
  {T : E →L[𝕜] E}
  (h₈ : IsCompactOperator T) (h₀ : (T : E →ₗ[𝕜] E).IsSymmetric) {r : ℝ} (h₂ : r > 0) :
  {μ : 𝕜 | HasEigenvalue (T : Module.End 𝕜 E) μ ∧ r ≤ ‖μ‖}.Finite := by
  by_contra hinf
  have hinf' : {μ : 𝕜 | HasEigenvalue (T : Module.End 𝕜 E) μ ∧ r ≤ ‖μ‖}.Infinite := hinf
  let μ : ℕ → 𝕜 := fun n => (hinf'.natEmbedding _ n : 𝕜)
  have hμmem : ∀ n, HasEigenvalue (T : Module.End 𝕜 E) (μ n) ∧ r ≤ ‖μ n‖ := fun n => (hinf'.natEmbedding _ n).2
  have hμinj : Function.Injective μ := fun a b h =>
    (hinf'.natEmbedding _).injective (Subtype.ext h)
  have hex : ∀ n, ∃ e : E, e ∈ eigenspace (T : Module.End 𝕜 E) (μ n) ∧ ‖e‖ = 1 := by
    intro n
    obtain ⟨v, hv, hv0⟩ := (hμmem n).1.exists_hasEigenvector
    refine ⟨(‖v‖⁻¹ : 𝕜) • v, Submodule.smul_mem _ _ hv, ?_⟩
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  choose e h₄ h₆ using hex
  have hsep : ∀ n m, n ≠ m → r ≤ ‖T (e n) - T (e m)‖ := fun n m hnm =>
    le_norm_sub_of_mem_eigenspace h₀ (fun h => hnm (hμinj h)) h₂.le (hμmem n).2 (h₄ n) (h₄ m)
      (h₆ n) (h₆ m)
  have hK : IsCompact (closure (T '' Metric.closedBall (0 : E) 1)) := h₈.isCompact_closure_image_closedBall 1
  have hin : ∀ n, T (e n) ∈ closure (T '' Metric.closedBall (0 : E) 1) := fun n =>
    subset_closure ⟨e n, by simp [h₆ n], rfl⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hin
  have hc : CauchySeq (fun n => T (e (φ n))) := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hc
  obtain ⟨N₀, hN₀⟩ := hc r h₂
  have := hN₀ N₀ le_rfl (N₀ + 1) (by omega)
  rw [dist_eq_norm] at this
  exact absurd (hsep (φ N₀) (φ (N₀ + 1)) (fun h => by have := hφ.injective h; omega)) (not_le.mpr this)

private lemma finiteDimensional_highPart
  {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
  {T : E →L[𝕜] E}
  (h₈ : IsCompactOperator T) (h₀ : (T : E →ₗ[𝕜] E).IsSymmetric) {r : ℝ} (h₂ : r > 0) :
  FiniteDimensional 𝕜 ↥(highPart T r) := by
  set M := {μ : 𝕜 | HasEigenvalue (T : Module.End 𝕜 E) μ ∧ r ≤ ‖μ‖} with hM
  have hfin : M.Finite := finite_setOf_hasEigenvalue_le_norm h₈ h₀ h₂
  have : ∀ μ : 𝕜, μ ∈ hfin.toFinset → FiniteDimensional 𝕜 ↥(eigenspace (T : Module.End 𝕜 E) μ) := by
    intro μ h₃
    rw [Set.Finite.mem_toFinset] at h₃
    exact finite_dimensional_eigenspace h₈ μ (fun h => by
      have h2 : r ≤ ‖μ‖ := h₃.2
      rw [h, norm_zero] at h2; exact absurd h2 (not_le.mpr h₂))
  have hle : highPart T r ≤ hfin.toFinset.sup fun μ => eigenspace (T : Module.End 𝕜 E) μ := by
    refine iSup₂_le fun μ h₃ => ?_
    if h : HasEigenvalue (T : Module.End 𝕜 E) μ then
      exact Finset.le_sup (f := fun μ => eigenspace (T : Module.End 𝕜 E) μ)
        (hfin.mem_toFinset.mpr ⟨h, h₃⟩)
    else
      rw [hasEigenvalue_iff, not_ne_iff] at h
      rw [h]; apply bot_le
  have : ∀ i : { x // x ∈ hfin.toFinset }, FiniteDimensional 𝕜 ↥(eigenspace (T : Module.End 𝕜 E) i) :=
    fun i => this i i.2
  have : FiniteDimensional 𝕜 ↥(hfin.toFinset.sup fun μ => eigenspace (T : Module.End 𝕜 E) μ) := by
    rw [Finset.sup_eq_iSup]
    have e : (⨆ μ ∈ hfin.toFinset, eigenspace (T : Module.End 𝕜 E) μ) =
      ⨆ i : { x // x ∈ hfin.toFinset }, eigenspace (T : Module.End 𝕜 E) i := by
      rw [iSup_subtype']
    rw [e]
    exact Submodule.finiteDimensional_iSup _
  exact Submodule.finiteDimensional_of_le hle

private lemma apply_mem_iSup_eigenspace_ne_zero
  {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
  {T : E →L[𝕜] E} {u : E}
  (h₉ : u ∈ ⨆ (μ : 𝕜) (_ : μ ≠ 0), eigenspace (T : Module.End 𝕜 E) μ) :
  T u ∈ ⨆ (μ : 𝕜) (_ : μ ≠ 0), eigenspace (T : Module.End 𝕜 E) μ := by
  refine Submodule.iSup_induction _
    (motive := fun u => T u ∈ ⨆ (μ : 𝕜) (_ : μ ≠ 0), eigenspace (T : Module.End 𝕜 E) μ) h₉
    (fun μ x hx => ?_) (by simp) (fun x y hx hy => ?_)
  ·
    if h₃ : μ = 0 then
      simp [h₃] at hx; simp [hx]
    else
      rw [iSup_pos h₃, mem_eigenspace_iff] at hx
      have hx' : T x = μ • x := hx
      rw [hx']
      refine Submodule.smul_mem _ μ (Submodule.mem_iSup_of_mem μ ?_)
      rw [iSup_pos h₃, mem_eigenspace_iff]
      show T x = μ • x
      exact hx'
  ·
    rw [map_add]; exact Submodule.add_mem _ hx hy

private lemma orthogonal_iSup_eigenspace_ne_zero_eq_ker
  {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
  {T : E →L[𝕜] E}
  (h₈ : IsCompactOperator T) (h₀ : (T : E →ₗ[𝕜] E).IsSymmetric) :
  (⨆ (μ : 𝕜) (_ : μ ≠ 0), eigenspace (T : Module.End 𝕜 E) μ)ᗮ = LinearMap.ker (T : E →ₗ[𝕜] E) := by
  set K : Submodule 𝕜 E := ⨆ (μ : 𝕜) (_ : μ ≠ 0), eigenspace (T : Module.End 𝕜 E) μ with hK
  apply le_antisymm
  ·
    intro v hv
    have hinv : ∀ w ∈ Kᗮ, T w ∈ Kᗮ := by
      intro w hw
      rw [Submodule.mem_orthogonal] at hw ⊢
      intro u h₉
      have e : inner 𝕜 u (T w) = inner 𝕜 ((T : E →ₗ[𝕜] E) u) w := (h₀ u w).symm
      rw [e]
      exact hw _ (apply_mem_iSup_eigenspace_ne_zero h₉)
    let S : ↥Kᗮ →L[𝕜] ↥Kᗮ := T.restrict hinv
    have hS_compact : IsCompactOperator S := h₈.restrict' hinv
    have hS_symm : (S : ↥Kᗮ →ₗ[𝕜] ↥Kᗮ).IsSymmetric := h₀.restrict_invariant hinv
    have hS0 : S = 0 := by
      rw [← eq_zero_of_forall_hasEigenvalue_eq_zero hS_compact hS_symm]
      intro μ h₃
      by_contra hμ0
      rw [hasEigenvalue_iff] at h₃
      apply h₃
      rw [eq_bot_iff]
      intro w hw
      rw [mem_eigenspace_iff] at hw
      have hw' : ((S w : Kᗮ) : E) = ((μ • w : Kᗮ) : E) := congrArg Subtype.val hw
      have hwE : (w : E) ∈ eigenspace (T : Module.End 𝕜 E) μ := by
        rw [mem_eigenspace_iff]
        apply hw'
      have hwK : (w : E) ∈ K := by
        refine Submodule.mem_iSup_of_mem μ ?_
        rw [iSup_pos hμ0]; apply hwE
      have hw0 : (w : E) ∈ K ⊓ Kᗮ := ⟨hwK, w.2⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hw0
      rw [Submodule.mem_bot]
      exact Subtype.ext hw0
    have h1 : ((S ⟨v, hv⟩ : Kᗮ) : E) = 0 := by rw [hS0]; rfl
    refine h1
  ·
    intro v hv
    have hv0 : v ∈ eigenspace (T : Module.End 𝕜 E) 0 := by
      rw [mem_eigenspace_iff, zero_smul]; apply hv
    rw [Submodule.mem_orthogonal]
    intro u h₉
    refine Submodule.iSup_induction _ (motive := fun u => inner 𝕜 u v = 0) h₉
      (fun μ x hx => ?_) (by simp) (fun x y hx hy => ?_)
    ·
      if h₃ : μ = 0 then
        simp [h₃] at hx; simp [hx]
      else
        rw [iSup_pos h₃] at hx
        exact h₀.orthogonalFamily_eigenspaces h₃ ⟨x, hx⟩ ⟨v, hv0⟩
    · rw [inner_add_left, hx, hy, add_zero]

private lemma highPart_sup_orthogonal_eq_top
  {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
  {T : E →L[𝕜] E}
  (h₈ : IsCompactOperator T) (h₀ : (T : E →ₗ[𝕜] E).IsSymmetric) {r : ℝ} (h₂ : r > 0) :
  highPart T r ⊔ (highPart T r)ᗮ = ⊤ := by
  have := finiteDimensional_highPart h₈ h₀ h₂
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

private lemma map_highPart_le_of_commute
  {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
  {T S : E →L[𝕜] E}
  (z : S.comp T = T.comp S) (r : ℝ) :
  Submodule.map (S : E →ₗ[𝕜] E) (highPart T r) ≤ highPart T r := by
  unfold highPart
  rw [Submodule.map_iSup]
  refine iSup_mono fun μ => ?_
  rw [Submodule.map_iSup]
  refine iSup_mono fun h₃ => ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_eigenspace_iff] at hx
  rw [mem_eigenspace_iff]
  have h := congrArg (fun A : E →L[𝕜] E => A x) z
  simp only [coe_comp, Function.comp_apply] at h
  show (T : E →ₗ[𝕜] E) (S x) = μ • S x
  have : T (S x) = S (T x) := h.symm
  rw [ContinuousLinearMap.coe_coe, this, show (T x) = μ • x from hx, map_smul]

private lemma adjoint_comp_eq_of_isSymmetric
  {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
  {T S : E →L[𝕜] E}
  (h₀ : (T : E →ₗ[𝕜] E).IsSymmetric) (z : S.comp T = T.comp S) :
  (adjoint S).comp T = T.comp (adjoint S) := by
  have h₈ : adjoint T = T := h₀.isSelfAdjoint.adjoint_eq
  have := congrArg adjoint z
  rw [adjoint_comp, adjoint_comp, h₈] at this
  apply this.symm

private lemma map_highPart_orthogonal_le_of_commute
  {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
  {T S : E →L[𝕜] E}
  (h₀ : (T : E →ₗ[𝕜] E).IsSymmetric) (z : S.comp T = T.comp S) (r : ℝ) :
  Submodule.map (S : E →ₗ[𝕜] E) (highPart T r)ᗮ ≤ (highPart T r)ᗮ := by
  rintro _ ⟨y, hy, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal] at hy
  rw [Submodule.mem_orthogonal]
  intro x hx
  have hx' : adjoint S x ∈ highPart T r :=
    map_highPart_le_of_commute (adjoint_comp_eq_of_isSymmetric h₀ z) r ⟨x, hx, rfl⟩
  rw [ContinuousLinearMap.coe_coe, ← adjoint_inner_left]
  exact hy _ hx'

private lemma iInf_highPart_orthogonal_eq_ker
  {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
  {T : E →L[𝕜] E}
  (h₈ : IsCompactOperator T) (h₀ : (T : E →ₗ[𝕜] E).IsSymmetric) :
  (⨅ (r : ℝ) (_ : r > 0), (highPart T r)ᗮ) = LinearMap.ker (T : E →ₗ[𝕜] E) := by
  rw [← orthogonal_iSup_eigenspace_ne_zero_eq_ker h₈ h₀]
  have e : (⨅ (r : ℝ) (_ : r > 0), (highPart T r)ᗮ) = (⨆ (r : ℝ) (_ : r > 0), highPart T r)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    refine iInf_congr fun r => ?_
    if h₂ : r > 0 then
      simp only [iInf_pos h₂, iSup_pos h₂]
    else
      simp only [iInf_neg h₂, iSup_neg h₂, Submodule.bot_orthogonal_eq_top]
  rw [e]
  congr 1
  apply le_antisymm
  ·
    refine iSup₂_le fun r h₂ => iSup₂_le fun μ h₃ => ?_
    have hμ0 : μ ≠ 0 := fun h => by rw [h, norm_zero] at h₃; exact absurd h₃ (not_le.mpr h₂)
    refine le_iSup₂_of_le μ hμ0 le_rfl
  ·
    refine iSup₂_le fun μ h₃ => ?_
    have h₂ : 0 < ‖μ‖ := norm_pos_iff.mpr h₃
    refine le_iSup₂_of_le ‖μ‖ h₂ (le_iSup₂_of_le μ le_rfl le_rfl)

private lemma exists_inf_highPart_orthogonal_eq_bot_of_not_le_ker
  {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
  {T : E →L[𝕜] E}
  (h₈ : IsCompactOperator T) (h₀ : (T : E →ₗ[𝕜] E).IsSymmetric) (X : Submodule 𝕜 E)
  (t : ∀ r : ℝ, r > 0 → X ⊓ (highPart T r)ᗮ = ⊥ ∨ X ≤ (highPart T r)ᗮ)
  (p : ¬ X ≤ LinearMap.ker (T : E →ₗ[𝕜] E)) :
  ∃ r : ℝ, r > 0 ∧ X ⊓ (highPart T r)ᗮ = ⊥ ∧
    ∃ L : ↥X →ₗ[𝕜] ↥(highPart T r), Function.Injective L := by
  by_contra hcon
  push Not at hcon
  apply p
  rw [← iInf_highPart_orthogonal_eq_ker h₈ h₀]
  refine le_iInf₂ fun r h₂ => ?_
  obtain h | h := t r h₂
  ·
    exfalso
    have := finiteDimensional_highPart h₈ h₀ h₂
    have hinj : Function.Injective
      (((highPart T r).orthogonalProjectionOnto : E →ₗ[𝕜] ↥(highPart T r)).comp X.subtype) := by
      intro a b hab
      apply Subtype.ext
      have h2 : (a : E) - b ∈ (highPart T r)ᗮ := by
        rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub, sub_eq_zero]
        apply hab
      have hmem : (a : E) - b ∈ X ⊓ (highPart T r)ᗮ := ⟨X.sub_mem a.2 b.2, h2⟩
      rw [h, Submodule.mem_bot, sub_eq_zero] at hmem
      apply hmem
    refine hcon r h₂ h _ hinj
  · exact h

private lemma le_ker_or_finiteDimensional_of_forall_inf_highPart_orthogonal
  {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
  {T : E →L[𝕜] E}
  (h₈ : IsCompactOperator T) (h₀ : (T : E →ₗ[𝕜] E).IsSymmetric) (X : Submodule 𝕜 E)
  (t : ∀ r : ℝ, r > 0 → X ⊓ (highPart T r)ᗮ = ⊥ ∨ X ≤ (highPart T r)ᗮ) :
  X ≤ LinearMap.ker (T : E →ₗ[𝕜] E) ∨ FiniteDimensional 𝕜 ↥X := by
  if p : X ≤ LinearMap.ker (T : E →ₗ[𝕜] E) then
    exact Or.inl p
  else
    obtain ⟨r, h₂, -, L, hL⟩ := exists_inf_highPart_orthogonal_eq_bot_of_not_le_ker h₈ h₀ X t p
    have := finiteDimensional_highPart h₈ h₀ h₂
    exact Or.inr (Module.Finite.of_injective L hL)
open Module.End in
/--
[ContinuousLinearMap_orthogonal_iSup_eigenspace_ne_zero_eq_ker](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_ContinuousLinearMap_orthogonal_iSup_eigenspace_ne_zero_eq_ker.lean)
-/
@[path]
private lemma main
  [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {T : E →L[𝕜] E}
-- given
  (h₈ : IsCompactOperator T)
  (h₀ : (T : E →ₗ[𝕜] E).IsSymmetric) :
-- imply
  (⨆ (μ : 𝕜) (_ : μ ≠ 0), eigenspace (T : Module.End 𝕜 E) μ)ᗮ = LinearMap.ker (T : E →ₗ[𝕜] E) :=
-- proof
  orthogonal_iSup_eigenspace_ne_zero_eq_ker h₈ h₀


-- created on 2026-10-23
-- updated on 2026-12-31
