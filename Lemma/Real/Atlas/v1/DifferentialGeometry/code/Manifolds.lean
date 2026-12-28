module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Def.v1.Atlas.DifferentialGeometry.code.Hypersurfaces
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.Hypersurfaces
public import Def.v1.Atlas.DifferentialGeometry.code.Manifolds.Part5
public import Structure.Hypersurface.IsTangentCurve.Eq.HasDerivAt.All_In
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.unusedVariables false
open LinearMap (ker range)
open Set Filter Hypersurface
open scoped Topology InnerProductSpace
open Finset


/--
[ContinuousLinearMap.range_eq_top_of_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {f : E →L[ℝ] ℝ}
-- given
  (h_f : f ≠ 0) :
-- imply
  (f : E →ₗ[ℝ] ℝ).range = ⊤ := by
-- proof
  rw [Submodule.eq_top_iff']
  intro c
  have ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact h_f (ContinuousLinearMap.ext (fun v => h v))
  exact ⟨(c / f v) • v, by simp [hv]⟩

/--
[inverse_function_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
@[path]
private lemma inverse_function_theorem_path
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [CompleteSpace E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [CompleteSpace F]
  {φ : E → F}
  {y : E}
  {f' : E ≃L[ℝ] F}
-- given
  (h_smooth : ContDiff ℝ ⊤ φ)
  (h_f : HasStrictFDerivAt φ (f' : E →L[ℝ] F) y) :
-- imply
  ∃ Φ : OpenPartialHomeomorph E F, (∀ x ∈ Φ.source, Φ x = φ x) ∧ y ∈ Φ.source ∧ IsOpen Φ.source ∧ IsOpen Φ.target ∧ ContDiffOn ℝ ⊤ Φ Φ.source ∧ ContDiffOn ℝ ⊤ Φ.symm Φ.target := by
-- proof
  let Φ₀ := h_f.toOpenPartialHomeomorph φ
  have hopen_equiv : IsOpen (Set.range (ContinuousLinearEquiv.toContinuousLinearMap
    (σ₁₂ := RingHom.id ℝ) (M₁ := E) (M₂ := F))) := ContinuousLinearEquiv.isOpen
  have hy_mem : fderiv ℝ φ y ∈ Set.range (ContinuousLinearEquiv.toContinuousLinearMap
    (σ₁₂ := RingHom.id ℝ) (M₁ := E) (M₂ := F)) := ⟨f', h_f.hasFDerivAt.fderiv.symm⟩
  have htop_ne : (⊤ : WithTop ℕ∞) ≠ 0 := WithTop.top_ne_coe
  have hcont_fderiv : Continuous (fderiv ℝ φ) := h_smooth.continuous_fderiv htop_ne
  let W := fderiv ℝ φ ⁻¹' Set.range ContinuousLinearEquiv.toContinuousLinearMap
  have hW_open : IsOpen W := hcont_fderiv.isOpen_preimage _ hopen_equiv
  have hy_W : y ∈ W := hy_mem
  let Φ := Φ₀.restrOpen W hW_open
  have hΦ_source : Φ.source = Φ₀.source ∩ W := Φ₀.restrOpen_source W hW_open
  have hy_source : y ∈ Φ.source := by
    rw [hΦ_source]
    exact ⟨h_f.mem_toOpenPartialHomeomorph_source, hy_W⟩
  have hΦ_eq : (Φ : E → F) = φ :=
    (Φ₀.coe_restrOpen hW_open).trans h_f.toOpenPartialHomeomorph_coe
  refine ⟨Φ, ?_, hy_source, Φ.open_source, Φ.open_target, ?_, ?_⟩
  ·
    intro x _
    exact congr_fun hΦ_eq x
  · exact hΦ_eq ▸ h_smooth.contDiffOn
  ·
    rw [Φ.open_target.contDiffOn_iff]
    intro a ha
    have hsymm_source : Φ.symm a ∈ Φ.source := Φ.map_target ha
    have hsymm_W : Φ.symm a ∈ W := by
      have hmem := hsymm_source
      rw [hΦ_source] at hmem
      simpa using hmem.2
    obtain ⟨e, he⟩ := hsymm_W
    apply Φ.contDiffAt_symm ha
    ·
      have hfderiv_eq : fderiv ℝ φ (Φ.symm a) = (e : E →L[ℝ] F) := he.symm
      have hhas_fderiv : HasFDerivAt φ (e : E →L[ℝ] F) (Φ.symm a) := by
        rw [← hfderiv_eq]
        exact (h_smooth.differentiable htop_ne).differentiableAt.hasFDerivAt
      rwa [hΦ_eq]
    · exact hΦ_eq ▸ h_smooth.contDiffAt

/--
[inverse_function_theorem_local_homeomorph](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
@[path]
private lemma inverse_function_theorem_local_homeomorph_path
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [CompleteSpace E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [CompleteSpace F]
  {φ : E → F}
  {y : E}
  {f' : E ≃L[ℝ] F}
-- given
  (h_smooth : ContDiff ℝ ⊤ φ)
  (h_f : HasStrictFDerivAt φ (f' : E →L[ℝ] F) y) :
-- imply
  ∃ Φ : OpenPartialHomeomorph E F, (∀ x ∈ Φ.source, Φ x = φ x) ∧ y ∈ Φ.source ∧ IsOpen Φ.source ∧ IsOpen Φ.target ∧ ContDiffOn ℝ ⊤ Φ Φ.source := by
-- proof
  let Φ := h_f.toOpenPartialHomeomorph φ
  exact ⟨Φ, fun _ _ => rfl,
    h_f.mem_toOpenPartialHomeomorph_source,
    Φ.open_source,
    Φ.open_target,
    h_smooth.contDiffOn⟩

/--
[IsLocalDefiningFunction.differentiableAt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
@[path]
private lemma differentiableAt_path
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y : E}
-- given
  (h_ψ : IsLocalDefiningFunction ψ M y) :
-- imply
  DifferentiableAt ℝ ψ y := by
-- proof
  obtain ⟨U, hUo, hyU, hψU, _⟩ := h_ψ.exists_open_nhd
  exact (hψU.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hyU)

/--
[mem_tangentSpace_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
@[path]
private lemma mem_tangentSpace_iff_path
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {y v : E} :
-- imply
  v ∈ tangentSpace ψ y ↔ fderiv ℝ ψ y v = 0 := by
-- proof
  simp [tangentSpace, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/--
[IsLocalDefiningFunction.eq_zero_of_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
@[path]
private lemma localDefiningFunction_eq_zero_of_mem_path
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y : E}
-- given
  (h_ψ : IsLocalDefiningFunction ψ M y)
  (h_y : y ∈ M) :
-- imply
  ψ y = 0 := by
-- proof
  obtain ⟨U, _, hyU, _, hU⟩ := h_ψ.exists_open_nhd
  exact (hU y hyU).mp h_y

/--
[IsLocalDefiningFunction.isRegularPoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
@[path]
private lemma localDefiningFunction_isRegularPoint_path
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y : E}
-- given
  (h_ψ : IsLocalDefiningFunction ψ M y) :
-- imply
  IsRegularPoint ψ y :=
-- proof
  ⟨differentiableAt_path h_ψ, h_ψ.fderiv_ne_zero⟩

/--
[IsSmoothLocalDefiningFunction.toIsLocalDefiningFunction](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
@[path]
private lemma toIsLocalDefiningFunction_path
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y : E}
-- given
  (h_y : y ∈ M)
  (h : IsSmoothLocalDefiningFunction ψ M y) :
-- imply
  IsLocalDefiningFunction ψ M y := by
-- proof
  obtain ⟨V, hVo, hyV, hψV, hzero, hderiv⟩ := h.exists_open_nhd
  exact {
    exists_open_nhd := ⟨V, hVo, hyV, hψV.of_le le_top, hzero⟩
    fderiv_ne_zero := hderiv y hyV h_y
  }

/--
[IsSmoothLocalDefiningFunction.eq_zero_of_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
@[path]
private lemma smoothLocalDefiningFunction_eq_zero_of_mem_path
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y : E}
-- given
  (h_ψ : IsSmoothLocalDefiningFunction ψ M y)
  (h_y : y ∈ M) :
-- imply
  ψ y = 0 := by
-- proof
  obtain ⟨V, _, hyV, _, hzero, _⟩ := h_ψ.exists_open_nhd
  exact (hzero y hyV).mp h_y

/--
[IsSmoothLocalDefiningFunction.isRegularPoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
@[path]
private lemma smoothLocalDefiningFunction_isRegularPoint_path
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y : E}
-- given
  (h_ψ : IsSmoothLocalDefiningFunction ψ M y)
  (h_y : y ∈ M) :
-- imply
  IsRegularPoint ψ y := by
-- proof
  obtain ⟨V, hVo, hyV, hψV, _, hderiv⟩ := h_ψ.exists_open_nhd
  exact ⟨(hψV.differentiableOn (by norm_num)).differentiableAt (hVo.mem_nhds hyV),
    hderiv y hyV h_y⟩

/--
[tangent_of_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
@[path]
private lemma tangent_of_curve_path
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y v : E}
  {c : ℝ → E}
-- given
  (h_ψ : IsLocalDefiningFunction ψ M y)
  (h_c : IsTangentCurve c M y v) :
-- imply
  v ∈ tangentSpace ψ y := by
-- proof
  rw [tangentSpace, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  obtain ⟨U, hUo, hyU, hψU, hzero⟩ := h_ψ.exists_open_nhd
  have hψ_diff : DifferentiableAt ℝ ψ y :=
    (hψU.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt (hUo.mem_nhds hyU)
  have hψ_hasFDerivAt : HasFDerivAt ψ (fderiv ℝ ψ y) y := hψ_diff.hasFDerivAt
  refine (show HasDerivAt (ψ ∘ c) ((fderiv ℝ ψ y) v) 0 from ?_).unique ?_
  ·
    exact (show HasFDerivAt ψ (fderiv ℝ ψ y) (c 0) by rwa [h_c.at_zero]).comp_hasDerivAt 0 h_c.hasDerivAt
  ·
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    have h1 : ∀ᶠ t in 𝓝 0, c t ∈ U := by
      exact h_c.hasDerivAt.continuousAt.preimage_mem_nhds
        (by rw [h_c.at_zero]; exact hUo.mem_nhds hyU)
    filter_upwards [h1, h_c.image_in_M] with t ht1 ht2
    simp [Function.comp, (hzero (c t) ht1).mp ht2]

/--
[curve_of_tangent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
@[path]
private lemma curve_of_tangent_path
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y v : E}
-- given
  (h_ψ : IsLocalDefiningFunction ψ M y)
  (h_y : y ∈ M)
  (h_v : v ∈ tangentSpace ψ y)
  (h_strict : HasStrictFDerivAt ψ (fderiv ℝ ψ y) y) :
-- imply
  ∃ c : ℝ → E, IsTangentCurve c M y v := by
-- proof
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hrange : (fderiv ℝ ψ y : E →ₗ[ℝ] ℝ).range = ⊤ :=
    main h_ψ.fderiv_ne_zero
  let g := h_strict.implicitFunction ψ (fderiv ℝ ψ y) hrange
  have hψ_zero : ψ y = 0 := by
    obtain ⟨U, _, hyU, _, hU⟩ := h_ψ.exists_open_nhd
    exact (hU y hyU).mp h_y
  have hg_zero : g 0 0 = y := by
    have := h_strict.implicitFunction_apply_image hrange
    rwa [hψ_zero] at this
  have hg_map : ∀ᶠ p : ℝ × (fderiv ℝ ψ y : E →ₗ[ℝ] ℝ).ker in
    𝓝 (0, (0 : (fderiv ℝ ψ y : E →ₗ[ℝ] ℝ).ker)),
    ψ (g p.1 p.2) = p.1 := by
    have := h_strict.map_implicitFunction_eq hrange
    rwa [hψ_zero] at this
  have hg_deriv : HasStrictFDerivAt (g 0)
    (fderiv ℝ ψ y : E →ₗ[ℝ] ℝ).ker.subtypeL 0 := by
    have := h_strict.to_implicitFunction hrange
    rwa [hψ_zero] at this
  have hv_mem : v ∈ (fderiv ℝ ψ y : E →ₗ[ℝ] ℝ).ker := by
    rwa [tangentSpace, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at h_v
  let w : (fderiv ℝ ψ y : E →ₗ[ℝ] ℝ).ker := ⟨v, hv_mem⟩
  have hderiv_c : HasDerivAt (fun t : ℝ => g 0 (t • w)) v 0 := by
    have hderiv_smul : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have key : (fun t : ℝ => t • w) 0 = 0 := by simp
    have hg' : HasFDerivAt (g 0) (fderiv ℝ ψ y : E →ₗ[ℝ] ℝ).ker.subtypeL
      ((fun t : ℝ => t • w) 0) := by
      simpa only [key] using hg_deriv.hasFDerivAt
    have hcomp := hg'.comp_hasDerivAt (x := (0 : ℝ)) hderiv_smul
    simp at hcomp
    exact hcomp
  let c (t : ℝ) : E := g 0 (t • w)
  refine ⟨c, ?_, ?_, ?_⟩
  ·
    show g 0 ((0 : ℝ) • w) = y
    simp [hg_zero]
  · exact hderiv_c
  ·
    show ∀ᶠ t in 𝓝 0, g 0 (t • w) ∈ M
    obtain ⟨U, hUo, hyU, _, hzero⟩ := h_ψ.exists_open_nhd
    have hψ_eq_zero : ∀ᶠ t in 𝓝 (0 : ℝ), ψ (g 0 (t • w)) = 0 := by
      have hcont_tw : ContinuousAt (fun t : ℝ => ((0 : ℝ), t • w)) 0 := by fun_prop
      have h0 : (fun t : ℝ => ((0 : ℝ), t • w)) 0 =
        (0, (0 : (fderiv ℝ ψ y : E →ₗ[ℝ] ℝ).ker)) := by simp
      have hmem := hcont_tw.eventually (h0 ▸ hg_map)
      simpa [Function.comp] using hmem
    have hcont_c : ContinuousAt c 0 := hderiv_c.continuousAt
    have hc_in_U : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U := by
      apply hcont_c.preimage_mem_nhds
      simp only [c, zero_smul, hg_zero]
      exact hUo.mem_nhds hyU
    filter_upwards [hψ_eq_zero, hc_in_U] with t ht1 ht2
    exact (hzero (g 0 (t • w)) ht2).mpr ht1

/--
[ContinuousLinearMap.range_eq_top_of_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
public abbrev ContinuousLinearMap.range_eq_top_of_ne_zero
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {f : E →L[ℝ] ℝ}
-- given
  (hf : f ≠ 0) :
-- imply
  (f : E →ₗ[ℝ] ℝ).range = ⊤ :=
-- proof
  main hf

/--
[inverse_function_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
public abbrev inverse_function_theorem
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [CompleteSpace E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [CompleteSpace F]
  {φ : E → F}
  {y : E}
  {f' : E ≃L[ℝ] F}
-- given
  (hφ_smooth : ContDiff ℝ ⊤ φ)
  (hf' : HasStrictFDerivAt φ (f' : E →L[ℝ] F) y) :
-- imply
  ∃ Φ : OpenPartialHomeomorph E F, (∀ x ∈ Φ.source, Φ x = φ x) ∧ y ∈ Φ.source ∧ IsOpen Φ.source ∧ IsOpen Φ.target ∧ ContDiffOn ℝ ⊤ Φ Φ.source ∧ ContDiffOn ℝ ⊤ Φ.symm Φ.target :=
-- proof
  inverse_function_theorem_path hφ_smooth hf'

/--
[inverse_function_theorem_local_homeomorph](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
public abbrev inverse_function_theorem_local_homeomorph
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [CompleteSpace E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [CompleteSpace F]
  {φ : E → F}
  {y : E}
  {f' : E ≃L[ℝ] F}
-- given
  (hφ_smooth : ContDiff ℝ ⊤ φ)
  (hf' : HasStrictFDerivAt φ (f' : E →L[ℝ] F) y) :
-- imply
  ∃ Φ : OpenPartialHomeomorph E F, (∀ x ∈ Φ.source, Φ x = φ x) ∧ y ∈ Φ.source ∧ IsOpen Φ.source ∧ IsOpen Φ.target ∧ ContDiffOn ℝ ⊤ Φ Φ.source :=
-- proof
  inverse_function_theorem_local_homeomorph_path hφ_smooth hf'

/--
[IsLocalDefiningFunction.differentiableAt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
public abbrev Hypersurface.IsLocalDefiningFunction.differentiableAt
  {n : ℕ}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y : E}
-- given
  (hψ : IsLocalDefiningFunction ψ M y) :
-- imply
  DifferentiableAt ℝ ψ y :=
-- proof
  differentiableAt_path hψ

/--
[mem_tangentSpace_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
public abbrev Hypersurface.mem_tangentSpace_iff
  {n : ℕ}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {y v : E} :
-- imply
  v ∈ tangentSpace ψ y ↔ fderiv ℝ ψ y v = 0 :=
-- proof
  mem_tangentSpace_iff_path

/--
[IsLocalDefiningFunction.eq_zero_of_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
public abbrev Hypersurface.IsLocalDefiningFunction.eq_zero_of_mem
  {n : ℕ}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y : E}
-- given
  (hψ : IsLocalDefiningFunction ψ M y)
  (hy : y ∈ M) :
-- imply
  ψ y = 0 :=
-- proof
  localDefiningFunction_eq_zero_of_mem_path hψ hy

/--
[IsLocalDefiningFunction.isRegularPoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
public abbrev Hypersurface.IsLocalDefiningFunction.isRegularPoint
  {n : ℕ}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y : E}
-- given
  (hψ : IsLocalDefiningFunction ψ M y) :
-- imply
  IsRegularPoint ψ y :=
-- proof
  localDefiningFunction_isRegularPoint_path hψ

/--
[IsSmoothLocalDefiningFunction.toIsLocalDefiningFunction](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
public abbrev Hypersurface.IsSmoothLocalDefiningFunction.toIsLocalDefiningFunction
  {n : ℕ}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y : E}
-- given
  (hy : y ∈ M)
  (h : IsSmoothLocalDefiningFunction ψ M y) :
-- imply
  IsLocalDefiningFunction ψ M y :=
-- proof
  toIsLocalDefiningFunction_path hy h

/--
[IsSmoothLocalDefiningFunction.eq_zero_of_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
public abbrev Hypersurface.IsSmoothLocalDefiningFunction.eq_zero_of_mem
  {n : ℕ}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y : E}
-- given
  (hψ : IsSmoothLocalDefiningFunction ψ M y)
  (hy : y ∈ M) :
-- imply
  ψ y = 0 :=
-- proof
  smoothLocalDefiningFunction_eq_zero_of_mem_path hψ hy

/--
[IsSmoothLocalDefiningFunction.isRegularPoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
public abbrev Hypersurface.IsSmoothLocalDefiningFunction.isRegularPoint
  {n : ℕ}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y : E}
-- given
  (hψ : IsSmoothLocalDefiningFunction ψ M y)
  (hy : y ∈ M) :
-- imply
  IsRegularPoint ψ y :=
-- proof
  smoothLocalDefiningFunction_isRegularPoint_path hψ hy

/--
[tangent_of_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
public abbrev Hypersurface.tangent_of_curve
  {n : ℕ}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y v : E}
  {c : ℝ → E}
-- given
  (hψ : IsLocalDefiningFunction ψ M y)
  (hc : IsTangentCurve c M y v) :
-- imply
  v ∈ tangentSpace ψ y :=
-- proof
  tangent_of_curve_path hψ hc

/--
[curve_of_tangent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Manifolds.lean)
-/
public abbrev Hypersurface.curve_of_tangent
  {n : ℕ}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {ψ : E → ℝ}
  {M : Set E}
  {y : E}
  {v : E}
-- given
  (hψ : IsLocalDefiningFunction ψ M y)
  (hy : y ∈ M)
  (hv : v ∈ tangentSpace ψ y)
  (hstrict : HasStrictFDerivAt ψ (fderiv ℝ ψ y) y) :
-- imply
  ∃ c : ℝ → E, IsTangentCurve c M y v :=
-- proof
  curve_of_tangent_path hψ hy hv hstrict


-- created on 2026-10-23
-- updated on 2026-12-19
