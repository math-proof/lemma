import Mathlib
import Initialize.Tactic.Attr.Basic
open UpperHalfPlane Complex Filter MeasureTheory Set
open scoped Topology


local notation "I" => Complex.I

noncomputable def reg (f : ℂ → ℂ) (z : ℂ) : ℂ := limUnder (𝓝[≠] z) f

private lemma reg_spec {f g : ℂ → ℂ} {z : ℂ}
  -- given
  (h_g : AnalyticAt ℂ g z)
  (h : ∀ᶠ w in 𝓝[≠] z, f w = g w) :
  -- imply
  (∀ᶠ w in 𝓝 z, reg f w = g w) ∧ ∀ᶠ w in 𝓝[≠] z, f w = reg f w := by
  -- proof
  rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at h
  obtain ⟨U, hU, hUo, hzU⟩ := h
  set A : Set ℂ := {w | AnalyticAt ℂ g w}
  have hAo : IsOpen A := isOpen_analyticAt ℂ g
  have hzA : z ∈ A := h_g
  have key : ∀ w ∈ U ∩ A, reg f w = g w := by
    rintro w ⟨hwU, hwA⟩
    apply Tendsto.limUnder_eq
    have hgc : Tendsto g (𝓝[≠] w) (𝓝 (g w)) :=
      (hwA : AnalyticAt ℂ g w).continuousAt.continuousWithinAt.tendsto
    refine hgc.congr' ?_
    have h1 : ∀ᶠ w' in 𝓝[≠] w, w' ∈ U := mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hwU)
    have h2 : ∀ᶠ w' in 𝓝[≠] w, w' ≠ z := by
      if hwz : w = z then
        subst hwz; exact self_mem_nhdsWithin
      else
        exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hwz)
    filter_upwards [h1, h2] with w' h1 h2
    exact (hU w' h1 h2).symm
  have hUA : U ∩ A ∈ 𝓝 z := (hUo.inter hAo).mem_nhds ⟨hzU, hzA⟩
  refine ⟨?_, ?_⟩
  ·
    filter_upwards [hUA] with w h_w
    exact key w h_w
  ·
    have h1 : ∀ᶠ w in 𝓝[≠] z, w ∈ U ∩ A := mem_nhdsWithin_of_mem_nhds hUA
    filter_upwards [h1, self_mem_nhdsWithin] with w h_w hwz
    rw [key w h_w, hU w h_w.1 hwz]

private lemma ofComplex_add_one {w : ℂ}
  -- given
  (h_w : w.im > 0) :
  -- imply
  ofComplex (w + 1) = (1 : ℝ) +ᵥ ofComplex w := by
  -- proof
  have h1 : 0 < (w + 1).im := by simpa using h_w
  apply UpperHalfPlane.ext
  rw [coe_vadd, ofComplex_apply_of_im_pos h1, ofComplex_apply_of_im_pos h_w, coe_mk, coe_mk]
  push_cast
  ring

private lemma finite_inter_of_locally_subsingleton {D K : Set ℝ}
  -- given
  (h_K : IsCompact K)
  (h_D : ∀ x : ℝ, ∀ᶠ x' in 𝓝[≠] x, x' ∉ D) :
  -- imply
  (D ∩ K).Finite := by
  -- proof
  have hU : ∀ x : ℝ, ∃ U ∈ 𝓝 x, U ∩ D ⊆ {x} := by
    intro x
    have := h_D x
    rw [eventually_nhdsWithin_iff] at this
    exact ⟨_, this, fun x' ⟨h1, h2⟩ => by
      by_contra h3
      exact h1 h3 h2⟩
  choose U hUn hUD using hU
  obtain ⟨t, -, hKt⟩ := h_K.elim_nhds_subcover U fun x _ => hUn x
  refine (t.finite_toSet).subset ?_
  rintro x ⟨hxD, hxK⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hKt hxK)
  have : x ∈ ({i} : Set ℝ) := hUD i ⟨hxi, hxD⟩
  rw [mem_singleton_iff] at this
  subst this
  exact hi

private lemma helper_main
  {ω : ℍ → ℂ} {Y y : ℝ}
  -- given
  (h_Y : Y ≥ 0)
  (h_per : ∀ τ : ℍ, ω ((1 : ℝ) +ᵥ τ) = ω τ)
  (h_cusp : Tendsto ω atImInfty (𝓝 0))
  (h_hol : ∀ τ : ℍ, Y < τ.im → ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
    ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = g z)
  (h_y : Y < y) :
  -- imply
  ∫ x in (0 : ℝ)..1, ω (ofComplex (x + y * I)) = 0 := by
  -- proof
  set F : ℂ → ℂ := fun z => ω (ofComplex z) with hF
  set G : ℂ → ℂ := reg F with hG
  have hholC : ∀ z : ℂ, Y < z.im → ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝[≠] z, F w = g w := fun z hz => h_hol ⟨z, h_Y.trans_lt hz⟩ hz
  have hGan : ∀ z : ℂ, Y < z.im → AnalyticAt ℂ G z := by
    intro z hz
    obtain ⟨g, h_g, hev⟩ := hholC z hz
    exact h_g.congr ((reg_spec h_g hev).1.mono fun w h_w => h_w.symm)
  have hGeq : ∀ z : ℂ, Y < z.im → ∀ᶠ w in 𝓝[≠] z, F w = G w := by
    intro z hz
    obtain ⟨g, h_g, hev⟩ := hholC z hz
    exact (reg_spec h_g hev).2
  have hGt : ∀ z : ℂ, Y < z.im → Tendsto F (𝓝[≠] z) (𝓝 (G z)) := by
    intro z hz
    have hc : Tendsto G (𝓝[≠] z) (𝓝 (G z)) :=
      (hGan z hz).continuousAt.continuousWithinAt.tendsto
    refine hc.congr' ((hGeq z hz).mono fun w h_w => h_w.symm)
  have hGper : ∀ z : ℂ, Y < z.im → G (z + 1) = G z := by
    intro z hz
    apply Tendsto.limUnder_eq
    have hmap : ∀ w : ℂ, w ∈ ({z + 1}ᶜ : Set ℂ) → w - 1 ∈ ({z}ᶜ : Set ℂ) := by
      intro w h_w
      simp only [mem_compl_iff, mem_singleton_iff] at h_w ⊢
      intro h
      exact h_w (by rw [← h]; ring)
    have hsh : Tendsto (fun w : ℂ => w - 1) (𝓝[≠] (z + 1)) (𝓝[≠] z) := by
      have := ((continuous_sub_right (1 : ℂ)).continuousWithinAt (s := {z + 1}ᶜ)
        (x := z + 1)).tendsto_nhdsWithin (t := {z}ᶜ) hmap
      simpa using this
    have h1 : Tendsto (fun w => F (w - 1)) (𝓝[≠] (z + 1)) (𝓝 (G z)) := (hGt z hz).comp hsh
    refine h1.congr' ?_
    have hpos : ∀ᶠ w in 𝓝[≠] (z + 1), 0 < (w - 1).im := by
      apply mem_nhdsWithin_of_mem_nhds
      have : 0 < ((z + 1) - 1).im := by simpa using h_Y.trans_lt hz
      exact (Complex.continuous_im.comp (continuous_sub_right (1 : ℂ))).isOpen_preimage _ isOpen_Ioi
        |>.mem_nhds this
    filter_upwards [hpos] with w h_w
    show ω (ofComplex (w - 1)) = ω (ofComplex w)
    rw [← h_per (ofComplex (w - 1)), ← ofComplex_add_one h_w, sub_add_cancel]
  have hGsmall : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ z : ℂ, A ≤ z.im → Y < z.im → ‖G z‖ ≤ ε := by
    intro ε hε
    have h1 := (Metric.tendsto_nhds.1 h_cusp) ε hε
    rw [Filter.Eventually, atImInfty_mem] at h1
    obtain ⟨A₀, hA₀⟩ := h1
    refine ⟨A₀ + 1, fun z hzA hzY => ?_⟩
    have hz0 : 0 < z.im := h_Y.trans_lt hzY
    have hmax : max A₀ 0 < z.im := max_lt (by linarith) hz0
    have hopen : Complex.im ⁻¹' Ioi (max A₀ 0) ∈ 𝓝 z :=
      (Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hmax
    have hev : ∀ᶠ w in 𝓝[≠] z, ‖F w‖ ≤ ε := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hopen] with w h_w
      have h_w' : max A₀ 0 < w.im := h_w
      have hw0 : 0 < w.im := (le_max_right _ _).trans_lt h_w'
      have hwA : A₀ ≤ (ofComplex w).im := by
        rw [ofComplex_apply_of_im_pos hw0]
        exact (le_max_left _ _).trans h_w'.le
      have := hA₀ _ hwA
      simp only [mem_ofPred_eq, dist_zero_right] at this
      exact this.le
    refine le_of_tendsto (hGt z hzY).norm hev
  set V : ℝ → ℂ := fun t => ∫ x in (0 : ℝ)..1, G (x + t * I) with hV
  have hVeq : ∀ y₁ y₂ : ℝ, Y < y₁ → Y < y₂ → V y₁ = V y₂ := by
    intro y₁ y₂ h1 h2
    have hdiff : DifferentiableOn ℂ G (uIcc (0 : ℝ) 1 ×ℂ uIcc y₁ y₂) := by
      intro s hs
      rw [mem_reProdIm] at hs
      have hsY : Y < s.im := by
        obtain h | h := mem_uIcc.1 hs.2 <;> linarith [h.1]
      refine (hGan s hsY).differentiableAt.differentiableWithinAt
    have key := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ⟨0, y₁⟩ ⟨1, y₂⟩
      hdiff
    dsimp only at key
    have hside : (∫ t in y₁..y₂, G (((1 : ℝ) : ℂ) + t * I)) =
      ∫ t in y₁..y₂, G (((0 : ℝ) : ℂ) + t * I) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have hYt : Y < t := by
        obtain h | h := mem_uIcc.1 ht <;> linarith [h.1]
      show G (((1 : ℝ) : ℂ) + t * I) = G (((0 : ℝ) : ℂ) + t * I)
      rw [← hGper (((0 : ℝ) : ℂ) + t * I) (by simpa using hYt)]
      congr 1
      push_cast
      ring
    rw [hside, add_sub_cancel_right, sub_eq_zero] at key
    apply key
  have hVsmall : ∀ ε : ℝ, 0 < ε → ‖V y‖ ≤ ε := by
    intro ε hε
    obtain ⟨A, hA⟩ := hGsmall ε hε
    set y₂ : ℝ := max A (Y + 1) with hy₂def
    have hy₂ : Y < y₂ := lt_max_iff.2 (Or.inr (by linarith))
    rw [hVeq y y₂ h_y hy₂]
    have : ‖V y₂‖ ≤ ε * |(1 : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x _
      have him : ((x : ℂ) + y₂ * I).im = y₂ := by simp
      apply hA
      ·
        rw [him]; exact le_max_left _ _
      ·
        rwa [him]
    simpa using this
  have hV0 : V y = 0 := by
    have : ‖V y‖ ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε => by rw [zero_add]; exact hVsmall ε hε
    exact norm_le_zero_iff.1 this
  have h_D : ∀ x : ℝ, ∀ᶠ x' in 𝓝[≠] x,
      x' ∉ {x : ℝ | F (x + y * I) ≠ G (x + y * I)} := by
    intro x
    have hℓ : Tendsto (fun x' : ℝ => (x' : ℂ) + y * I) (𝓝[≠] x)
      (𝓝[≠] ((x : ℂ) + y * I)) := by
      refine ((continuous_ofReal.add continuous_const).continuousWithinAt).tendsto_nhdsWithin
        ?_
      intro x' hx'
      simp only [mem_compl_iff, mem_singleton_iff] at hx' ⊢
      intro h
      apply hx'
      have := congrArg Complex.re h
      simpa using this
    have hev := hGeq ((x : ℂ) + y * I) (by simpa using h_y)
    filter_upwards [hℓ.eventually hev] with x' hx'
    intro hne
    exact hne hx'
  have hfin := finite_inter_of_locally_subsingleton (isCompact_Icc (a := (0 : ℝ)) (b := 1)) h_D
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc (0 : ℝ) 1 →
      F (x + y * I) = G (x + y * I) := by
    filter_upwards [hfin.countable.ae_notMem volume] with x hx hxI
    by_contra hne
    exact hx ⟨hne, Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hxI)⟩
  calc
    _ = V y := intervalIntegral.integral_congr_ae hae
    _ = 0 := hV0

open Filter in
open scoped Topology in
/--
[UpperHalfPlane_intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_UpperHalfPlane_intervalIntegral_eq_zero_of_periodic_of_tendsto_atImInfty.lean)
-/
@[path]
private lemma main
  {ω : ℍ → ℂ}
  {Y y : ℝ}
-- given
  (h_Y : Y ≥ 0)
  (h_per : ∀ τ : ℍ, ω ((1 : ℝ) +ᵥ τ) = ω τ)
  (h_cusp : Tendsto ω atImInfty (𝓝 0))
  (h_hol : ∀ τ : ℍ, Y < τ.im → ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧ ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) = g z)
  (h_y : Y < y) :
-- imply
  ∫ x in (0 : ℝ)..1, ω (ofComplex (x + y * I)) = 0 :=
-- proof
  helper_main h_Y h_per h_cusp h_hol h_y


-- created on 2026-10-23
-- updated on 2026-12-17
