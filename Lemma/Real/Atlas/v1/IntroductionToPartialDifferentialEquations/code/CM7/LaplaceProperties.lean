module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.IntroductionToPartialDifferentialEquations.code.CM7.LaplaceProperties.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option maxHeartbeats 800000
open Set Metric MeasureTheory Topology Filter CM7


/--
[laplacian_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {u v : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
  {x : Fin n → ℝ}
-- given
  (h : IsOpen Ω)
  (h₀ : ContDiffOn ℝ 2 u Ω)
  (h₁ : ContDiffOn ℝ 2 v Ω)
  (h₂ : x ∈ Ω) :
-- imply
  Laplacian n (fun x => u x - v x) x = Laplacian n u x - Laplacian n v x := by
-- proof
  have hu_diff : ∀ᶠ y in nhds x, DifferentiableAt ℝ u y := by
    have : DifferentiableOn ℝ u Ω := h₀.differentiableOn (by norm_num)
    filter_upwards [h.mem_nhds h₂] with y hy
    exact this.differentiableAt (h.mem_nhds hy)
  have hv_diff : ∀ᶠ y in nhds x, DifferentiableAt ℝ v y := by
    have : DifferentiableOn ℝ v Ω := h₁.differentiableOn (by norm_num)
    filter_upwards [h.mem_nhds h₂] with y hy
    exact this.differentiableAt (h.mem_nhds hy)
  have hu2 : ∀ i : Fin n, DifferentiableAt ℝ (fun y => fderiv ℝ u y (Pi.single i 1)) x := by
    intro i
    have : ContDiffOn ℝ (1 + 1) u Ω := by exact_mod_cast h₀
    exact (((contDiffOn_succ_iff_fderiv_of_isOpen h).mp this).2.2.differentiableOn
      (by norm_num)).differentiableAt (h.mem_nhds h₂) |>.clm_apply (differentiableAt_const _)
  have hv2 : ∀ i : Fin n, DifferentiableAt ℝ (fun y => fderiv ℝ v y (Pi.single i 1)) x := by
    intro i
    have : ContDiffOn ℝ (1 + 1) v Ω := by exact_mod_cast h₁
    exact (((contDiffOn_succ_iff_fderiv_of_isOpen h).mp this).2.2.differentiableOn
      (by norm_num)).differentiableAt (h.mem_nhds h₂) |>.clm_apply (differentiableAt_const _)
  simp only [CM7.Laplacian]
  rw [← Finset.sum_sub_distrib]
  congr 1; ext i
  have h_inner : ∀ᶠ y in nhds x, fderiv ℝ (fun z => u z - v z) y (Pi.single i 1) =
    fderiv ℝ u y (Pi.single i 1) - fderiv ℝ v y (Pi.single i 1) := by
    filter_upwards [hu_diff, hv_diff] with y hy_u hy_v
    rw [fderiv_fun_sub hy_u hy_v, sub_apply]
  rw [Filter.EventuallyEq.fderiv_eq h_inner]
  rw [fderiv_fun_sub (hu2 i) (hv2 i)]
  simp [sub_apply]

/--
[laplacian_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.laplacian_sub
  {n : ℕ}
  {u v : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
  {x : Fin n → ℝ}
-- given
  (hΩ : IsOpen Ω)
  (hu : ContDiffOn ℝ 2 u Ω)
  (hv : ContDiffOn ℝ 2 v Ω)
  (hx : x ∈ Ω) :
-- imply
  Laplacian n (fun x => u x - v x) x = Laplacian n u x - Laplacian n v x :=
-- proof
  main hΩ hu hv hx

/--
[laplacian_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.laplacian_neg
  {n : ℕ}
  {u : (Fin n → ℝ) → ℝ} :
-- imply
  Laplacian n (fun x => -u x) = fun x => -Laplacian n u x := by
-- proof
  ext x
  simp only [CM7.Laplacian, ← Finset.sum_neg_distrib]
  congr 1
  ext i
  have h1 : ∀ y, fderiv ℝ (fun x => -u x) y = -fderiv ℝ u y := fun y => fderiv_fun_neg
  simp_rw [h1, neg_apply]
  rw [fderiv_fun_neg]
  simp



/--
[laplacian_const](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.laplacian_const
  {n : ℕ}
  {c : ℝ} :
-- imply
  Laplacian n (fun _ : Fin n → ℝ => c) = fun _ => 0 := by
-- proof
  ext x
  simp only [CM7.Laplacian]
  apply Finset.sum_eq_zero
  intro i _
  have h1 : ∀ y : Fin n → ℝ, fderiv ℝ (fun _ : Fin n → ℝ => c) y = 0 :=
    fun y => fderiv_const_apply c
  simp_rw [h1]
  simp [fderiv_const_apply]



/--
[harmonic_is_contDiffOn](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.harmonic_is_contDiffOn
  {n : ℕ}
  {u : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
-- given
  (hu : IsHarmonic u Ω) :
-- imply
  ContDiffOn ℝ 2 u Ω :=
-- proof
  hu.contDiffOn



/--
[IsHarmonic.sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.IsHarmonic.sub
  {n : ℕ}
  {u v : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
-- given
  (hu : IsHarmonic u Ω)
  (hΩ : IsOpen Ω)
  (hv : IsHarmonic v Ω) :
-- imply
  IsHarmonic (fun x => u x - v x) Ω where
    contDiffOn := hu.contDiffOn.sub hv.contDiffOn
    laplacian_eq_zero := by
      intro x hx
      rw [laplacian_sub hΩ hu.contDiffOn hv.contDiffOn hx]
      rw [hu.laplacian_eq_zero x hx, hv.laplacian_eq_zero x hx, sub_self]



/--
[IsHarmonic.neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.IsHarmonic.neg
  {n : ℕ}
  {u : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
-- given
  (hu : IsHarmonic u Ω) :
-- imply
  IsHarmonic (fun x => -u x) Ω where
    contDiffOn := hu.contDiffOn.neg
    laplacian_eq_zero := by
      intro x hx
      simp [laplacian_neg, hu.laplacian_eq_zero x hx]



/--
[gradNormSquaredIntegral_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.gradNormSquaredIntegral_nonneg
  {n : ℕ}
  {w : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)} :
-- imply
  gradNormSquaredIntegral w Ω ≥ 0 := by
-- proof
  simp only [gradNormSquaredIntegral, ge_iff_le]
  apply integral_nonneg
  intro x; positivity



/--
[gradNormSquared_integrableOn](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.gradNormSquared_integrableOn
  {n : ℕ}
  {w : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
-- given
  (_ : IsOpen Ω)
  (hΩb : Bornology.IsBounded Ω)
  (hcont_fderiv : ContinuousOn (fun x => fderiv ℝ w x) (closure Ω)) :
-- imply
  IntegrableOn (fun x => ‖fderiv ℝ w x‖ ^ 2) Ω := by
-- proof
  have hK : IsCompact (closure Ω) := hΩb.isCompact_closure
  have hf_cont : ContinuousOn (fun x => ‖fderiv ℝ w x‖ ^ 2) (closure Ω) :=
    hcont_fderiv.norm.pow 2
  exact (hf_cont.integrableOn_compact hK).mono_set subset_closure



/--
[fderiv_continuousOn_of_contDiffOn](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.fderiv_continuousOn_of_contDiffOn
  {n : ℕ}
  {w : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
-- given
  (hΩo : IsOpen Ω)
  (hw_c1 : ContDiffOn ℝ 1 w Ω) :
-- imply
  ContinuousOn (fun x => fderiv ℝ w x) Ω :=
-- proof
  hw_c1.continuousOn_fderiv_of_isOpen hΩo le_rfl



/--
[grad_zero_of_gradNormSquaredIntegral_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.grad_zero_of_gradNormSquaredIntegral_zero
  {n : ℕ}
  {w : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
-- given
  (hΩo : IsOpen Ω)
  (_ : DifferentiableOn ℝ w Ω)
  (hw_c1 : ContDiffOn ℝ 1 w Ω)
  (hΩb : Bornology.IsBounded Ω)
  (hcont_fderiv : ContinuousOn (fun x => fderiv ℝ w x) (closure Ω))
  (hw : gradNormSquaredIntegral w Ω = 0) :
-- imply
  ∀ x ∈ Ω, fderiv ℝ w x = 0 := by
-- proof
  set g : (Fin n → ℝ) → ℝ := fun x => ‖fderiv ℝ w x‖ ^ 2 with hg_def
  have hg_int := gradNormSquared_integrableOn (w := w) (Ω := Ω) hΩo hΩb hcont_fderiv
  have hfderiv_cont := fderiv_continuousOn_of_contDiffOn (w := w) (Ω := Ω) hΩo hw_c1
  have hg_cont : ContinuousOn g Ω := (ContinuousOn.norm hfderiv_cont).pow 2
  have hg_nonneg_ae : (0 : (Fin n → ℝ) → ℝ) ≤ᵐ[MeasureTheory.MeasureSpace.volume.restrict Ω] g := by
    rw [Filter.EventuallyLE, ae_restrict_iff' hΩo.measurableSet]
    exact ae_of_all _ (fun x _ => by positivity)
  have hg_ae : g =ᵐ[MeasureTheory.MeasureSpace.volume.restrict Ω] 0 := by
    rwa [← setIntegral_eq_zero_iff_of_nonneg_ae hg_nonneg_ae hg_int]
  have hg_zero : Set.EqOn g (fun _ => (0 : ℝ)) Ω :=
    Measure.eqOn_open_of_ae_eq hg_ae hΩo hg_cont continuousOn_const
  intro x hx
  have h := hg_zero hx
  simp [hg_def] at h
  exact h



/--
[gradNormSquared_zero_implies_constant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.gradNormSquared_zero_implies_constant
  {n : ℕ}
  {w : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
-- given
  (hΩo : IsOpen Ω)
  (hΩc : IsConnected Ω)
  (hΩb : Bornology.IsBounded Ω)
  (hw_diff : DifferentiableOn ℝ w Ω)
  (hw_c1 : ContDiffOn ℝ 1 w Ω)
  (hw_cont : ContinuousOn w (closure Ω))
  (hcont_fderiv : ContinuousOn (fun x => fderiv ℝ w x) (closure Ω))
  (hw : gradNormSquaredIntegral w Ω = 0) :
-- imply
  ∃ c : ℝ, ∀ x ∈ closure Ω, w x = c := by
-- proof
  have h_fderiv_zero : Set.EqOn (fderiv ℝ w) 0 Ω :=
    fun x hx => grad_zero_of_gradNormSquaredIntegral_zero (w := w) (Ω := Ω) hΩo hw_diff hw_c1 hΩb hcont_fderiv hw x hx
  obtain ⟨c, hc_Ω⟩ := hΩo.exists_is_const_of_fderiv_eq_zero hΩc.isPreconnected hw_diff h_fderiv_zero
  have hc_closure : Set.EqOn w (fun _ => c) (closure Ω) :=
    Set.EqOn.of_subset_closure
      (fun x hx => hc_Ω x hx)
      hw_cont
      continuousOn_const
      subset_closure
      le_rfl
  exact ⟨c, fun x hx => hc_closure hx⟩



/--
[not_isBounded_univ_fin_real](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.not_isBounded_univ_fin_real
  {n : ℕ}
-- given
  (hn : 0 < n) :
-- imply
  ¬ Bornology.IsBounded (Set.univ : Set (Fin n → ℝ)) := by
-- proof
  rw [Metric.isBounded_iff_subset_closedBall 0]
  push Not
  intro r
  let i₀ : Fin n := ⟨0, hn⟩
  let x : Fin n → ℝ := Function.update 0 i₀ (|r| + 1)
  intro h
  have hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) r := h (Set.mem_univ x)
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have h1 : ‖x i₀‖ ≤ ‖x‖ := norm_le_pi_norm x i₀
  have h2 : x i₀ = |r| + 1 := by simp [x, Function.update_self]
  have h3 : ‖x i₀‖ = |r| + 1 := by rw [h2]; simp; linarith [abs_nonneg r]
  have h4 : |r| + 1 ≤ r := by linarith
  linarith [abs_nonneg r, le_abs_self r]



/--
[frontier_nonempty_of_bounded_open_connected](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.frontier_nonempty_of_bounded_open_connected
  {n : ℕ}
  {Ω : Set (Fin n → ℝ)}
-- given
  (hn : 0 < n)
  (_ : IsOpen Ω)
  (_ : IsConnected Ω)
  (hΩb : Bornology.IsBounded Ω)
  (hΩne : Ω.Nonempty) :
-- imply
  (frontier Ω).Nonempty := by
-- proof
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hclopen : IsClopen Ω := isClopen_iff_frontier_eq_empty.mpr h
  have hΩ_univ : Ω = Set.univ := hclopen.eq_univ hΩne
  rw [hΩ_univ] at hΩb
  exact absurd hΩb (not_isBounded_univ_fin_real hn)



/--
[normalDerivative_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.normalDerivative_sub
  {n : ℕ}
  {u v : (Fin n → ℝ) → ℝ}
  {x : Fin n → ℝ}
-- given
  (hu : DifferentiableAt ℝ u x)
  (hv : DifferentiableAt ℝ v x) :
-- imply
  NormalDerivative n (fun y => u y - v y) x = NormalDerivative n u x - NormalDerivative n v x := by
-- proof
  simp only [NormalDerivative]
  have h : (fun y => u y - v y) = u - v := rfl
  rw [h, fderiv_sub hu hv]
  rfl



/--
[differentiableAt_of_contDiffOn_closure](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.differentiableAt_of_contDiffOn_closure
  {n : ℕ}
  {u : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
  {x : Fin n → ℝ}
-- given
  (_ : IsOpen Ω)
  (_ : ContDiffOn ℝ 2 u Ω)
  (_ : ContinuousOn u (closure Ω))
  (hu_diff_closure : ∀ x ∈ closure Ω, DifferentiableAt ℝ u x)
  (hx : x ∈ closure Ω) :
-- imply
  DifferentiableAt ℝ u x :=
-- proof
  hu_diff_closure x hx



/--
[fderiv_zero_on_frontier_of_zero_on_open](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.fderiv_zero_on_frontier_of_zero_on_open
  {n : ℕ}
  {w : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
  {x : Fin n → ℝ}
-- given
  (_ : IsOpen Ω)
  (h_zero : ∀ y ∈ Ω, fderiv ℝ w y = 0)
  (hcont_fderiv : ContinuousOn (fun x => fderiv ℝ w x) (closure Ω))
  (hx : x ∈ frontier Ω) :
-- imply
  fderiv ℝ w x = 0 := by
-- proof
  have hx_cl : x ∈ closure Ω := frontier_subset_closure hx
  have h_eq : Set.EqOn (fun x => fderiv ℝ w x) (fun _ => 0) (closure Ω) :=
    Set.EqOn.of_subset_closure h_zero hcont_fderiv continuousOn_const subset_closure le_rfl
  exact h_eq hx_cl



/--
[gradNormSquared_zero_implies_normalDerivative_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.gradNormSquared_zero_implies_normalDerivative_zero
  {n : ℕ}
  {w : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
  {x : Fin n → ℝ}
-- given
  (hΩo : IsOpen Ω)
  (hΩb : Bornology.IsBounded Ω)
  (hw_diff : DifferentiableOn ℝ w Ω)
  (hw_c1 : ContDiffOn ℝ 1 w Ω)
  (hcont_fderiv : ContinuousOn (fun x => fderiv ℝ w x) (closure Ω))
  (hw : gradNormSquaredIntegral w Ω = 0)
  (hx : x ∈ frontier Ω) :
-- imply
  NormalDerivative n w x = 0 := by
-- proof
  have h_fderiv_zero : ∀ y ∈ Ω, fderiv ℝ w y = 0 :=
    grad_zero_of_gradNormSquaredIntegral_zero (w := w) (Ω := Ω) hΩo hw_diff hw_c1 hΩb hcont_fderiv hw
  have h_fderiv_frontier : fderiv ℝ w x = 0 :=
    fderiv_zero_on_frontier_of_zero_on_open (w := w) (Ω := Ω) hΩo h_fderiv_zero hcont_fderiv hx
  simp [NormalDerivative, h_fderiv_frontier]



/--
[boundary_energy_nonpos_robin](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.boundary_energy_nonpos_robin
  {n : ℕ}
  {w : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
  {α : ℝ}
-- given
  (_ : IsOpen Ω)
  (_ : Bornology.IsBounded Ω)
  (hα : 0 < α)
  (hbc : ∀ x ∈ frontier Ω, NormalDerivative n w x + α * w x = 0) :
-- imply
  boundaryEnergyIntegral w Ω ≤ 0 := by
-- proof
  simp only [boundaryEnergyIntegral]
  have h_eq : Set.EqOn (fun x => w x * NormalDerivative n w x)
    (fun x => -(α * (w x * w x))) (frontier Ω) := by
    intro x hx
    simp only
    have hnd : NormalDerivative n w x = -(α * w x) := by linarith [hbc x hx]
    rw [hnd]; ring
  rw [setIntegral_congr_fun measurableSet_frontier h_eq]
  apply setIntegral_nonpos measurableSet_frontier
  intro x _
  nlinarith [sq_nonneg (w x)]



/--
[boundary_energy_zero_neumann](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.boundary_energy_zero_neumann
  {n : ℕ}
  {w : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
-- given
  (_ : IsOpen Ω)
  (_ : Bornology.IsBounded Ω)
  (hbc : ∀ x ∈ frontier Ω, NormalDerivative n w x = 0) :
-- imply
  boundaryEnergyIntegral w Ω = 0 := by
-- proof
  simp only [boundaryEnergyIntegral]
  have h : Set.EqOn (fun x => w x * NormalDerivative n w x) (fun _ => (0 : ℝ)) (frontier Ω) :=
    fun x hx => by simp [hbc x hx]
  rw [setIntegral_congr_fun measurableSet_frontier h, setIntegral_const, smul_zero]



/--
[boundary_energy_zero_mixed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.boundary_energy_zero_mixed
  {n : ℕ}
  {w : (Fin n → ℝ) → ℝ}
  {Ω : Set (Fin n → ℝ)}
  {S_D S_N : Set (Fin n → ℝ)}
-- given
  (_ : IsOpen Ω)
  (_ : Bornology.IsBounded Ω)
  (hcover : frontier Ω = S_D ∪ S_N)
  (_ : Disjoint S_D S_N)
  (hbc_D : ∀ x ∈ S_D, w x = 0)
  (hbc_N : ∀ x ∈ S_N, NormalDerivative n w x = 0) :
-- imply
  boundaryEnergyIntegral w Ω = 0 := by
-- proof
  simp only [boundaryEnergyIntegral]
  have h : Set.EqOn (fun x => w x * NormalDerivative n w x) (fun _ => (0 : ℝ)) (frontier Ω) := by
    intro x hx
    rw [hcover] at hx
    obtain hx | hx := hx
    · simp [hbc_D x hx]
    · simp [hbc_N x hx]
  rw [setIntegral_congr_fun measurableSet_frontier h, setIntegral_const, smul_zero]



/--
[sphericalAvgFun_differentiableOn_Ioo](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.sphericalAvgFun_differentiableOn_Ioo
  {n : ℕ}
  {u : (Fin n → ℝ) → ℝ}
  {x : Fin n → ℝ}
  {R : ℝ}
-- given
  (_ : 0 < R)
  (hu : IsHarmonic u (Metric.ball x R)) :
-- imply
  DifferentiableOn ℝ (sphericalAvgFun u x) (Set.Ioo 0 R) := by
-- proof
  have huc := hu.contDiffOn
  set μ := (Measure.hausdorffMeasure (↑(n - 1) : ℝ) : Measure (Fin n → ℝ))
  obtain hfin | hfin := eq_or_ne (μ (Metric.sphere (0 : Fin n → ℝ) 1)) ⊤
  ·
    have heq : sphericalAvgFun u x = fun _ => 0 := by
      ext r
      show MeasureTheory.average (μ.restrict (Metric.sphere (0 : Fin n → ℝ) 1)) (fun ω => u (x + r • ω)) = 0
      rw [setAverage_eq]
      have : (μ.real (Metric.sphere (0 : Fin n → ℝ) 1)) = 0 := by
        simp [Measure.real, hfin]
      rw [this, inv_zero, zero_smul]
    simp [heq]
  ·
    have hfin' : μ (Metric.sphere (0 : Fin n → ℝ) 1) < ⊤ := lt_top_iff_ne_top.mpr hfin
    set ν := μ.restrict (Metric.sphere (0 : Fin n → ℝ) 1)
    have hν_fin : IsFiniteMeasure ν := ⟨by rwa [Measure.restrict_apply_univ]⟩
    set c : ℝ := (μ.real (Metric.sphere (0 : Fin n → ℝ) 1))⁻¹
    have heq_fn : sphericalAvgFun u x = c • (fun r => ∫ ω, u (x + r • ω) ∂ν) := by
      ext r; exact setAverage_eq μ _ _
    rw [heq_fn]
    apply DifferentiableOn.const_smul
    intro r₀ hr₀
    apply DifferentiableAt.differentiableWithinAt
    apply HasDerivAt.differentiableAt
    set s := Set.Ioo (r₀ / 2) ((r₀ + R) / 2)
    have hs_nhds : s ∈ nhds r₀ := isOpen_Ioo.mem_nhds
      ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
    have hs_pos : ∀ r ∈ s, 0 < r := fun r hr => by linarith [hr.1, hr₀.1]
    have hs_lt_R : ∀ r ∈ s, r < R := fun r hr => by linarith [hr.2, hr₀.2]
    have hmem_ball : ∀ r ∈ s, ∀ ω ∈ Metric.sphere (0 : Fin n → ℝ) 1,
      x + r • ω ∈ Metric.ball x R := by
      intro r hr ω hω
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hs_pos r hr).le]
      have hω1 : ‖ω‖ = 1 := by rwa [Metric.mem_sphere, dist_eq_norm, sub_zero] at hω
      rw [hω1, mul_one]; exact hs_lt_R r hr
    have hu_diff_at : ∀ r ∈ s, ∀ ω ∈ Metric.sphere (0 : Fin n → ℝ) 1,
      DifferentiableAt ℝ u (x + r • ω) := by
      intro r hr ω hω
      exact (huc.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
        (isOpen_ball.mem_nhds (hmem_ball r hr ω hω))
    have hF_cont : ∀ r ∈ s, ContinuousOn (fun ω => u (x + r • ω))
      (Metric.sphere (0 : Fin n → ℝ) 1) := by
      intro r hr
      have hcont_aff : Continuous (fun ω : Fin n → ℝ => x + r • ω) :=
        (continuous_const : Continuous (fun _ : Fin n → ℝ => x)).add
          ((continuous_const : Continuous (fun _ : Fin n → ℝ => r)).smul continuous_id)
      exact huc.continuousOn.comp hcont_aff.continuousOn
        (fun ω hω => hmem_ball r hr ω hω)
    set K := Metric.closedBall x ((r₀ + R) / 2)
    have hK_compact : IsCompact K := isCompact_closedBall x _
    have hK_sub : K ⊆ Metric.ball x R :=
      Metric.closedBall_subset_ball (by linarith [hr₀.2])
    have hfderiv_cont : ContinuousOn (fderiv ℝ u) (Metric.ball x R) := by
      exact ((contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).mp
        (show ContDiffOn ℝ (1 + 1) u (Metric.ball x R) by exact_mod_cast huc)).2.2.continuousOn
    have hbdd_fderiv : ∃ M : ℝ, ∀ y ∈ K, ‖fderiv ℝ u y‖ ≤ M := by
      have := hK_compact.bddAbove_image (hfderiv_cont.norm.mono hK_sub)
      obtain ⟨M, hM⟩ := this
      exact ⟨M, fun y hy => hM ⟨y, hy, rfl⟩⟩
    obtain ⟨M, hM⟩ := hbdd_fderiv
    have hr₀s : r₀ ∈ s := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
    have hν_eq : ν.restrict (Metric.sphere (0 : Fin n → ℝ) 1) = ν :=
      Measure.restrict_restrict_of_subset (fun _ h => h)
    have norm_of_mem_sphere : ∀ ω ∈ Metric.sphere (0 : Fin n → ℝ) 1, ‖ω‖ = 1 :=
      fun ω hω => by rwa [Metric.mem_sphere, dist_eq_norm, sub_zero] at hω
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (F := fun r ω => u (x + r • ω))
      (F' := fun r ω => fderiv ℝ u (x + r • ω) ω)
      (bound := fun _ => M + 1)
      hs_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
    ·
      filter_upwards [hs_nhds] with r hr
      exact (hF_cont r hr).aestronglyMeasurable isClosed_sphere.measurableSet
    ·
      have hint : IntegrableOn (fun ω => u (x + r₀ • ω)) (Metric.sphere (0 : Fin n → ℝ) 1) ν :=
        (hF_cont r₀ hr₀s).integrableOn_compact (μ := ν) (isCompact_sphere _ _)
      exact hν_eq ▸ hint
    ·
      have hcont_deriv : ContinuousOn (fun ω => fderiv ℝ u (x + r₀ • ω) ω) (Metric.sphere (0 : Fin n → ℝ) 1) := by
        intro ω hω
        apply ContinuousWithinAt.clm_apply
        ·
          have hcont_aff : Continuous (fun ω' : Fin n → ℝ => x + r₀ • ω') :=
            (continuous_const : Continuous (fun _ : Fin n → ℝ => x)).add
              ((continuous_const : Continuous (fun _ : Fin n → ℝ => r₀)).smul continuous_id)
          exact (hfderiv_cont.comp hcont_aff.continuousOn
            (fun ω' hω' => hmem_ball r₀ hr₀s ω' hω')).continuousWithinAt hω
        · exact continuousWithinAt_id
      exact hcont_deriv.aestronglyMeasurable isClosed_sphere.measurableSet
    ·
      apply ae_restrict_of_forall_mem isClosed_sphere.measurableSet
      intro ω hω r hr
      have hω1 := norm_of_mem_sphere ω hω
      have hpt : x + r • ω ∈ K := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (hs_pos r hr).le, hω1, mul_one]
        linarith [hr.2]
      calc
        _ ≤ ‖fderiv ℝ u (x + r • ω)‖ * ‖ω‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * 1 := by
          rw [hω1]
          exact mul_le_mul_of_nonneg_right (hM _ hpt) zero_le_one
        _ ≤ M + 1 := by linarith
    · exact integrable_const _
    ·
      apply ae_restrict_of_forall_mem isClosed_sphere.measurableSet
      intro ω hω r hr
      have hu_da := hu_diff_at r hr ω hω
      have h_aff : HasDerivAt (fun t => x + t • ω) ω r := by
        have h1 : HasDerivAt (fun t => t • ω) ((1 : ℝ) • ω) r :=
          (hasDerivAt_id' r).smul_const ω
        have h2 : HasDerivAt (fun _ => x) 0 r := hasDerivAt_const r x
        have h3 := h2.add h1
        simp only [one_smul, zero_add] at h3; exact h3
      exact hu_da.hasFDerivAt.comp_hasDerivAt r h_aff



/--
[sphericalMean_at_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.sphericalMean_at_zero
  {n : ℕ}
  {u : (Fin n → ℝ) → ℝ}
  {x : Fin n → ℝ}
  {R : ℝ}
-- given
  (_ : 0 < R)
  (_ : IsHarmonic u (Metric.ball x R)) :
-- imply
  sphericalMean u x 0 = u x := by
-- proof
  simp [sphericalMean]



/--
[mvp_max_const_on_ball](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.mvp_max_const_on_ball
  {n : ℕ}
  {u : (Fin n → ℝ) → ℝ}
  {q : Fin n → ℝ}
  {r : ℝ}
  {M : ℝ}
  {Ω : Set (Fin n → ℝ)}
-- given
  (hr : 0 < r)
  (hball : Metric.closedBall q r ⊆ Ω)
  (hcont : ContinuousOn u Ω)
  (hmvp_q : u q = MeasureTheory.average (volume.restrict (Metric.ball q r)) (fun y => u y))
  (hle : ∀ y ∈ Metric.ball q r, u y ≤ M)
  (hqM : u q = M) :
-- imply
  ∀ y ∈ Metric.ball q r, u y = M := by
-- proof
  have hμ_pos : (volume (Metric.ball q r)) ≠ 0 := (measure_ball_pos volume q hr).ne'
  have hμ_fin : (volume (Metric.ball q r)) ≠ ⊤ := measure_ball_lt_top.ne
  have hreal_pos : (0 : ℝ) < volume.real (Metric.ball q r) :=
    ENNReal.toReal_pos hμ_pos hμ_fin
  have hcont_ball : ContinuousOn u (Metric.closedBall q r) := hcont.mono hball
  have hint_u : IntegrableOn u (Metric.ball q r) volume :=
    (hcont_ball.integrableOn_compact (isCompact_closedBall q r)).mono_set ball_subset_closedBall
  have hint_M : IntegrableOn (fun _ => M) (Metric.ball q r) volume := integrableOn_const
  have hle_ae : u ≤ᶠ[ae (volume.restrict (Metric.ball q r))] (fun _ => M) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hle y hy
  have havg_eq : MeasureTheory.average (volume.restrict (Metric.ball q r)) (fun y => u y) = M := by linarith [hmvp_q, hqM]
  have hint_eq : ∫ y in Metric.ball q r, u y = ∫ y in Metric.ball q r, (fun _ => M) y := by
    rw [setAverage_eq] at havg_eq
    simp only [setIntegral_const, smul_eq_mul]
    have h := havg_eq
    rw [smul_eq_mul] at h
    field_simp at h ⊢
    linarith
  have hae_eq : u =ᶠ[ae (volume.restrict (Metric.ball q r))] (fun _ => M) := by
    exact (integral_eq_iff_of_ae_le hint_u hint_M hle_ae).mp hint_eq
  have hcont_u_ball : ContinuousOn u (Metric.ball q r) :=
    hcont_ball.mono ball_subset_closedBall
  have heq_on : EqOn u (fun _ => M) (Metric.ball q r) :=
    Measure.eqOn_open_of_ae_eq hae_eq isOpen_ball hcont_u_ball continuousOn_const
  intro y hy
  exact heq_on hy



/--
[strong_max_principle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.strong_max_principle
  {n : ℕ}
  {Ω : Set (Fin n → ℝ)}
  {u : (Fin n → ℝ) → ℝ}
  {p : Fin n → ℝ}
-- given
  (hΩo : IsOpen Ω)
  (hΩc : IsConnected Ω)
  (hmvp : HasVolumeMVP u Ω)
  (hp : p ∈ Ω)
  (hmax : ∀ x ∈ Ω, u x ≤ u p) :
-- imply
  ∀ x ∈ Ω, u x = u p := by
-- proof
  set M := u p with hM_def
  set A := Ω ∩ u ⁻¹' {M}
  set B := Ω ∩ (u ⁻¹' {M})ᶜ
  suffices h : Ω ⊆ A by
    intro x hx; exact (h hx).2
  have hB_open : IsOpen B := by
    simpa using hmvp.1.isOpen_inter_preimage hΩo isOpen_compl_singleton
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro q ⟨hqΩ, hqM⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩo q hqΩ
    refine ⟨r / 2, half_pos hr, ?_⟩
    intro y hy
    have hcball : Metric.closedBall q (r / 2) ⊆ Ω := by
      intro z hz
      exact hball (lt_of_le_of_lt (mem_closedBall.mp hz) (half_lt_self hr))
    constructor
    · exact hcball (Metric.ball_subset_closedBall hy)
    ·
      have hmvp_q : u q = MeasureTheory.average (volume.restrict (Metric.ball q (r / 2))) (fun z => u z) :=
        hmvp.2 q (r / 2) hqΩ (half_pos hr) hcball
      exact mvp_max_const_on_ball (u := u) (q := q) (r := r / 2) (M := M) (Ω := Ω)
        (half_pos hr) hcball hmvp.1 hmvp_q
        (fun z hz => hmax z (hcball (Metric.ball_subset_closedBall hz))) hqM y hy
  by_contra h_not_sub
  obtain ⟨x, hx, hxnA⟩ := not_subset.mp h_not_sub
  have hxB : x ∈ B := ⟨hx, fun hxM => hxnA ⟨hx, hxM⟩⟩
  have hΩA : (Ω ∩ A).Nonempty := ⟨p, hp, hp, rfl⟩
  have hΩB : (Ω ∩ B).Nonempty := ⟨x, hx, hxB⟩
  have hcover : Ω ⊆ A ∪ B := by
    intro z hz
    obtain h | h := eq_or_ne (u z) M
    ·
      left
      exact ⟨hz, h⟩
    ·
      right
      exact ⟨hz, h⟩
  have hpc : IsPreconnected Ω := hΩc.isPreconnected
  have hΩAB := hpc A B hA_open hB_open hcover hΩA hΩB
  obtain ⟨z, _, hzA, hzB⟩ := hΩAB
  exact hzB.2 hzA.2



/--
[strong_min_principle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM7/LaplaceProperties.lean)
-/
public abbrev CM7.strong_min_principle
  {n : ℕ}
  {Ω : Set (Fin n → ℝ)}
  {u : (Fin n → ℝ) → ℝ}
  {p : Fin n → ℝ}
-- given
  (hΩo : IsOpen Ω)
  (hΩc : IsConnected Ω)
  (hmvp : HasVolumeMVP u Ω)
  (hp : p ∈ Ω)
  (hmin : ∀ x ∈ Ω, u p ≤ u x) :
-- imply
  ∀ x ∈ Ω, u x = u p := by
-- proof
  set v := fun x => -u x
  have hmvp_neg : HasVolumeMVP v Ω := by
    constructor
    · exact hmvp.1.neg
    ·
      intro x R hx hR hball
      have huv := hmvp.2 x R hx hR hball
      show v x = MeasureTheory.average (volume.restrict (Metric.ball x R)) (fun y => v y)
      simp only [v]
      have hneg_avg : MeasureTheory.average (volume.restrict (Metric.ball x R)) (fun y => -u y) =
        -MeasureTheory.average (volume.restrict (Metric.ball x R)) (fun y => u y) := by
        simp [MeasureTheory.average, integral_neg]
      rw [hneg_avg]
      linarith
  have hmax_neg : ∀ x ∈ Ω, v x ≤ v p := fun x hx => by
    simp only [v]; linarith [hmin x hx]
  have h := strong_max_principle hΩo hΩc hmvp_neg hp hmax_neg
  intro x hx
  have := h x hx
  simp only [v] at this
  linarith
-- Weak maximum principle for harmonic functions: if $u$ is harmonic on a bounded connected open
-- set $\Omega$ and continuous on $\overline{\Omega}$, then for every $x \in \overline{\Omega}$ there
-- is a point $q \in \partial \Omega$ with $u(x) \leq u(q)$.


-- created on 2026-10-23
-- updated on 2026-12-22
