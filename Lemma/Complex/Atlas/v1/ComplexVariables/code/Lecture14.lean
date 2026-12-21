module
public import Def.v1.Atlas.ComplexVariables.code.Lecture14
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Complex MeasureTheory Metric Set Filter Topology Classical


/--
[residue_eq_of_differentiableOn_annulus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
@[path]
private lemma main
  {a : ℂ}
  {r R : ℝ}
  {f : ℂ → ℂ}
  {s : Set ℂ}
-- given
  (h_r : r > 0)
  (h_le : r ≤ R)
  (h_s : s.Countable)
  (h_c : ContinuousOn f (closedBall a R \ ball a r))
  (h_d : ∀ z ∈ (ball a R \ closedBall a r) \ s, DifferentiableAt ℂ f z) :
-- imply
  residue f a R = residue f a r := by
-- proof
  unfold residue
  congr 1
  exact circleIntegral_eq_of_differentiable_on_annulus_off_countable h_r h_le h_s h_c h_d

/--
[main'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
@[path]
private lemma residue_eq_of_differentiableOn_annulus_alt_path
  {a : ℂ}
  {r R : ℝ}
  {f : ℂ → ℂ}
-- given
  (h_r : r > 0)
  (h_le : r ≤ R)
  (h_c : ContinuousOn f (closedBall a R \ ball a r))
  (h_d : ∀ z ∈ ball a R \ closedBall a r, DifferentiableAt ℂ f z) :
-- imply
  residue f a R = residue f a r :=
-- proof
  main h_r h_le (s := ∅) Set.countable_empty h_c
    (fun z hz => h_d z hz.1)

/--
[circleIntegral.integral_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
@[path]
private lemma circleIntegral_integral_neg_path
  {f : ℂ → ℂ}
  {c : ℂ}
  {R : ℝ} :
-- imply
  circleIntegral (fun z => -f z) c R = -circleIntegral (fun z => f z) c R := by
-- proof
  simp only [circleIntegral, smul_neg, intervalIntegral.integral_neg]
set_option maxHeartbeats 999999 in

/--
[principal_part_integral_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
@[path]
private lemma principal_part_integral_eq_path
  {c a₀ : ℂ}
  {R r₀ : ℝ}
  {f : ℂ → ℂ}
-- given
  (h_R : R > 0)
  (h_r₀ : r₀ > 0)
  (h_rd₀ : closedBall a₀ r₀ ⊆ ball c R)
  (h_f_cont : ContinuousOn f (sphere a₀ r₀)) :
-- imply
  circleIntegral (fun z => (2 * ↑Real.pi * I)⁻¹ * circleIntegral (fun w => (w - z)⁻¹ * f w) a₀ r₀) c R = -circleIntegral (fun w => f w) a₀ r₀ := by
-- proof
  have hconv : ∀ z, (2 * ↑Real.pi * I)⁻¹ * circleIntegral (fun w => (w - z)⁻¹ * f w) a₀ r₀ =
    -((2 * ↑Real.pi * I)⁻¹ * circleIntegral (fun w => (z - w)⁻¹ * f w) a₀ r₀) := by
    intro z
    have : (fun w => (w - z)⁻¹ * f w) = (fun w => -((z - w)⁻¹ * f w)) := by
      ext w; rw [show w - z = -(z - w) by ring, inv_neg, neg_mul]
    rw [this, circleIntegral_integral_neg_path, mul_neg]
  simp_rw [hconv]
  rw [circleIntegral_integral_neg_path]
  congr 1
  have hsph_ball : ∀ w ∈ sphere a₀ r₀, w ∈ ball c R :=
    fun w hw => h_rd₀ (sphere_subset_closedBall hw)
  have hne : ∀ w ∈ sphere a₀ r₀, ∀ z ∈ sphere c R, z ≠ w := by
    intro w hw z hz hzw; rw [hzw] at hz
    have := hsph_ball w hw; rw [mem_ball] at this; rw [mem_sphere] at hz; linarith
  simp_rw [show ∀ z, (2 * ↑Real.pi * I)⁻¹ * circleIntegral (fun w => (z - w)⁻¹ * f w) a₀ r₀ =
    (2 * ↑Real.pi * I)⁻¹ • circleIntegral (fun w => (z - w)⁻¹ * f w) a₀ r₀ from
    fun z => (smul_eq_mul _ _).symm]
  rw [circleIntegral.integral_smul, smul_eq_mul]
  suffices h_swap :
    circleIntegral (fun z => circleIntegral (fun w => (z - w)⁻¹ * f w) a₀ r₀) c R =
    circleIntegral (fun w => circleIntegral (fun z => (z - w)⁻¹ * f w) c R) a₀ r₀ by
    rw [h_swap]
    simp_rw [show ∀ z w : ℂ, (z - w)⁻¹ * f w = f w * (z - w)⁻¹ from fun z w => mul_comm _ _]
    simp_rw [show ∀ w : ℂ, (fun z => f w * (z - w)⁻¹) = (fun z => f w • (z - w)⁻¹) from
      fun w => by ext z; rw [smul_eq_mul]]
    simp_rw [circleIntegral.integral_smul, smul_eq_mul]
    rw [circleIntegral.integral_congr h_r₀.le (fun w hw => by rw [circleIntegral.integral_sub_inv_of_mem_ball (hsph_ball w hw)])]
    simp_rw [show ∀ w : ℂ, f w * (2 * ↑Real.pi * I) = (2 * ↑Real.pi * I) • f w from
      fun w => by rw [mul_comm, smul_eq_mul]]
    rw [circleIntegral.integral_smul, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  simp only [circleIntegral]
  simp_rw [← intervalIntegral.integral_smul]
  simp_rw [show ∀ x y z : ℂ, x • (y • z) = y • (x • z) from fun x y z => by
    simp only [smul_eq_mul]; ring]
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp_rw [intervalIntegral.integral_of_le hle]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  apply IntegrableOn.mono_set _ (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simp_rw [deriv_circleMap, smul_eq_mul]
  have hf_comp : ContinuousOn (f ∘ circleMap a₀ r₀) (Icc 0 (2 * Real.pi)) := by
    apply h_f_cont.comp (continuous_circleMap a₀ r₀).continuousOn
    intro t _; exact circleMap_mem_sphere a₀ h_r₀.le t
  apply ContinuousOn.mul
  ·
    apply ContinuousOn.mul
    ·
      exact ((continuous_circleMap 0 R).continuousOn.comp continuousOn_fst (mapsTo_univ _ _))
    ·
      exact continuousOn_const
  ·
    apply ContinuousOn.mul
    ·
      apply ContinuousOn.mul
      ·
        exact ((continuous_circleMap 0 r₀).continuousOn.comp continuousOn_snd (mapsTo_univ _ _))
      ·
        exact continuousOn_const
    ·
      apply ContinuousOn.mul
      ·
        apply ContinuousOn.inv₀
          (f := fun x : ℝ × ℝ => circleMap c R x.1 - circleMap a₀ r₀ x.2)
        ·
          exact ((continuous_circleMap c R).comp continuous_fst).continuousOn.sub
            (((continuous_circleMap a₀ r₀).comp continuous_snd).continuousOn)
        ·
          intro ⟨s, t⟩ ⟨hs, ht⟩
          simp only at hs ht
          exact sub_ne_zero.mpr (hne (circleMap a₀ r₀ t) (circleMap_mem_sphere a₀ h_r₀.le t)
            (circleMap c R s) (circleMap_mem_sphere c h_R.le s))
      ·
        exact hf_comp.comp continuousOn_snd (fun ⟨_, t⟩ ⟨_, ht⟩ => ht)

/--
[logDeriv_sub_zpow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
@[path]
private lemma logDeriv_sub_zpow_path
  {b z : ℂ}
  {n : ℤ}
-- given
  (h_z : z ≠ b) :
-- imply
  logDeriv (fun x => (x - b) ^ n) z = n / (z - b) := by
-- proof
  have hzb : z - b ≠ 0 := sub_ne_zero.mpr h_z
  have : (fun x => (x - b) ^ n) = (fun x => x ^ n) ∘ (fun x => x - b) := by ext; simp
  rw [this, logDeriv_comp]
  · simp [logDeriv_zpow]
  · exact differentiableAt_zpow.mpr (Or.inl hzb)
  · exact differentiableAt_id.sub (differentiableAt_const b)

/--
[logDeriv_zero_decomposition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
@[path]
private lemma logDeriv_zero_decomposition_path
  {a : ℂ}
  {ε : ℝ}
  {f g : ℂ → ℂ}
  {n : ℕ}
-- given
  (h_ε : ε > 0)
  (h_g_hol : ∀ z ∈ closedBall a ε, DifferentiableAt ℂ g z)
  (h_g_ne : ∀ z ∈ sphere a ε, g z ≠ 0)
  (h_f_nhds : ∀ z ∈ sphere a ε, ∀ᶠ w in 𝓝 z, f w = (w - a) ^ n * g w) :
-- imply
  EqOn (logDeriv f) (fun z => (n : ℂ) / (z - a) + logDeriv g z) (sphere a ε) := by
-- proof
  intro z hz
  have hza : z ≠ a := ne_of_mem_sphere hz h_ε.ne'
  have hfe : f =ᶠ[𝓝 z] fun w => (w - a) ^ n * g w := h_f_nhds z hz
  have hlf : logDeriv f z = logDeriv (fun w => (w - a) ^ n * g w) z := by
    unfold logDeriv; simp only [Pi.div_apply]; rw [hfe.deriv_eq, hfe.eq_of_nhds]
  rw [hlf]
  have hg_diff : DifferentiableAt ℂ g z := h_g_hol z (sphere_subset_closedBall hz)
  have hg_nez : g z ≠ 0 := h_g_ne z hz
  have hpow_diff : DifferentiableAt ℂ (fun w => (w - a) ^ n) z :=
    (differentiableAt_id.sub (differentiableAt_const a)).pow n
  have hpow_ne : (z - a) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hza)
  have key := logDeriv_mul (f := fun w => (w - a) ^ n) (g := g) z hpow_ne hg_nez hpow_diff hg_diff
  have key' : logDeriv (fun w : ℂ => (w - a) ^ n * g w) z =
      logDeriv (fun w => (w - a) ^ n) z + logDeriv g z := key
  rw [key']
  congr 1
  have heq : (fun w : ℂ => (w - a) ^ n) = (fun w => (w - a) ^ (n : ℤ)) := by
    ext w; simp [zpow_natCast]
  rw [heq, logDeriv_sub_zpow_path hza]; simp

/--
[logDeriv_pole_decomposition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
@[path]
private lemma logDeriv_pole_decomposition_path
  {b : ℂ}
  {ε : ℝ}
  {f g : ℂ → ℂ}
  {k : ℕ}
-- given
  (h_ε : ε > 0)
  (h_g_hol : ∀ z ∈ closedBall b ε, DifferentiableAt ℂ g z)
  (h_g_ne : ∀ z ∈ sphere b ε, g z ≠ 0)
  (h_f_eq : ∀ z ∈ sphere b ε, ∀ᶠ w in 𝓝 z, f w = Inv.inv ((w - b) ^ k) * g w) :
-- imply
  EqOn (logDeriv f) (fun z => -(k : ℂ) / (z - b) + logDeriv g z) (sphere b ε) := by
-- proof
  intro z hz
  have hzb : z ≠ b := by
    intro h; rw [h] at hz; simp at hz; linarith [h_ε]
  have hfe : f =ᶠ[𝓝 z] fun w => Inv.inv ((w - b) ^ k) * g w := h_f_eq z hz
  have hlf : logDeriv f z = logDeriv (fun w => Inv.inv ((w - b) ^ k) * g w) z := by
    unfold logDeriv
    simp only [Pi.div_apply]
    rw [hfe.deriv_eq, hfe.eq_of_nhds]
  rw [hlf]
  have hg_diff : DifferentiableAt ℂ g z := h_g_hol z (sphere_subset_closedBall hz)
  have hg_nez : g z ≠ 0 := h_g_ne z hz
  have hpow_diff : DifferentiableAt ℂ (fun w => Inv.inv ((w - b) ^ k)) z := by
    apply DifferentiableAt.inv
    · exact (differentiableAt_id.sub (differentiableAt_const b)).pow k
    · exact pow_ne_zero k (sub_ne_zero.mpr hzb)
  have hpow_ne : Inv.inv ((z - b) ^ k) ≠ 0 := inv_ne_zero (pow_ne_zero k (sub_ne_zero.mpr hzb))
  have key : logDeriv (fun w : ℂ => Inv.inv ((w - b) ^ k) * g w) z =
      logDeriv (fun w => Inv.inv ((w - b) ^ k)) z + logDeriv g z :=
    logDeriv_mul z hpow_ne hg_nez hpow_diff hg_diff
  rw [key]
  congr 1
  have heq : (fun w : ℂ => Inv.inv ((w - b) ^ k)) = (fun w => (w - b) ^ (-1 * (k : ℤ))) := by
    ext w; simp [zpow_neg, zpow_natCast]
  rw [heq, logDeriv_sub_zpow_path hzb]
  push_cast; ring

/--
[circleIntegral_logDeriv_eq_zero_of_image_in_unit_ball](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
@[path]
private lemma circleIntegral_logDeriv_eq_zero_of_image_in_unit_ball_path
  {c : ℂ}
  {R : ℝ}
  {ψ : ℂ → ℂ}
-- given
  (h_R : R > 0)
  (h_ψ_diff : ∀ z ∈ sphere c R, DifferentiableAt ℂ ψ z)
  (h_ψ_bound : ∀ z ∈ sphere c R, ‖ψ z - 1‖ < 1) :
-- imply
  circleIntegral (fun z => logDeriv ψ z) c R = 0 := by
-- proof
  have hψ_slit : ∀ z ∈ sphere c R, ψ z ∈ slitPlane := fun z hz => by
    have h := h_ψ_bound z hz
    have : ψ z = 1 + (ψ z - 1) := by ring
    rw [this]; exact mem_slitPlane_of_norm_lt_one h
  exact circleIntegral.integral_eq_zero_of_hasDerivWithinAt h_R.le fun z hz => by
    have heq : deriv (log ∘ ψ) z = logDeriv ψ z :=
      Complex.deriv_log_comp_eq_logDeriv (h_ψ_diff z hz) (hψ_slit z hz)
    rw [← heq]
    exact ((h_ψ_diff z hz).clog (hψ_slit z hz)).hasDerivAt.hasDerivWithinAt

/--
[rouche_integral_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
@[path]
private lemma rouche_integral_eq_path
  {c : ℂ}
  {R : ℝ}
  {f g : ℂ → ℂ}
-- given
  (h_R : R > 0)
  (h_f_diff : ∀ z ∈ closedBall c R, DifferentiableAt ℂ f z)
  (h_g_diff : ∀ z ∈ closedBall c R, DifferentiableAt ℂ g z)
  (h_bound : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖)
  (h_f_int : CircleIntegrable (logDeriv f) c R)
  (h_g_int : CircleIntegrable (logDeriv g) c R) :
-- imply
  (2 * ↑Real.pi * I)⁻¹ * circleIntegral (fun z => logDeriv g z) c R = (2 * ↑Real.pi * I)⁻¹ * circleIntegral (fun z => logDeriv f z) c R := by
-- proof
  congr 1
  have hf_ne : ∀ z ∈ sphere c R, f z ≠ 0 := by
    intro z hz hfz; have := h_bound z hz; rw [hfz, norm_zero] at this
    exact not_lt.mpr (norm_nonneg _) this
  have hg_ne : ∀ z ∈ sphere c R, g z ≠ 0 := by
    intro z hz hgz; have := h_bound z hz; rw [hgz, sub_zero] at this; exact lt_irrefl _ this
  have hψ_bound : ∀ z ∈ sphere c R, ‖g z / f z - 1‖ < 1 := by
    intro z hz
    have hfz := hf_ne z hz
    rw [div_sub_one hfz, norm_div, div_lt_one (norm_pos_iff.mpr hfz), norm_sub_rev]
    exact h_bound z hz
  have hsphere_sub : sphere c R ⊆ closedBall c R := sphere_subset_closedBall
  have hgf_diff : ∀ z ∈ sphere c R, DifferentiableAt ℂ (fun z => g z / f z) z :=
    fun z hz => (h_g_diff z (hsphere_sub hz)).div (h_f_diff z (hsphere_sub hz)) (hf_ne z hz)
  have h_zero :=
    circleIntegral_logDeriv_eq_zero_of_image_in_unit_ball_path h_R hgf_diff hψ_bound
  have h_eq : EqOn (logDeriv (fun z => g z / f z))
    (fun z => logDeriv g z - logDeriv f z) (sphere c R) :=
    fun z hz => logDeriv_div z (hg_ne z hz) (hf_ne z hz)
      (h_g_diff z (hsphere_sub hz)) (h_f_diff z (hsphere_sub hz))
  rw [circleIntegral.integral_congr h_R.le h_eq] at h_zero
  rw [circleIntegral.integral_sub h_g_int h_f_int] at h_zero
  exact sub_eq_zero.mp h_zero

/--
[analyticAt_of_mem_ball_of_closedBall](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
@[path]
private lemma analyticAt_of_mem_ball_of_closedBall_path
  {c a : ℂ}
  {R : ℝ}
  {f : ℂ → ℂ}
-- given
  (h_f : ∀ z ∈ closedBall c R, DifferentiableAt ℂ f z)
  (h_a : a ∈ ball c R) :
-- imply
  AnalyticAt ℂ f a :=
-- proof
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (eventually_of_mem (isOpen_ball.mem_nhds h_a) (fun w hw => h_f w (ball_subset_closedBall hw)))

/--
[analyticOrderAt_ne_top_in_ball](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
@[path]
private lemma analyticOrderAt_ne_top_in_ball_path
  {c a : ℂ}
  {R : ℝ}
  {f : ℂ → ℂ}
-- given
  (h_R : R > 0)
  (h_f : ∀ z ∈ closedBall c R, DifferentiableAt ℂ f z)
  (h_f_ne : ∀ z ∈ sphere c R, f z ≠ 0)
  (h_a : a ∈ ball c R) :
-- imply
  analyticOrderAt f a ≠ ⊤ := by
-- proof
  have ⟨w, hw, hfw⟩ : ∃ w ∈ ball c R, f w ≠ 0 := by
    by_contra h_all; push Not at h_all
    have hcont : ContinuousOn f (closedBall c R) :=
      fun z hz => (h_f z hz).continuousAt.continuousWithinAt
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ ∈ sphere c R := ⟨c + R, by simp [abs_of_pos h_R]⟩
    apply h_f_ne w₀ hw₀
    have hw₀_cl : w₀ ∈ closure (ball c R) := by
      rw [closure_ball c (ne_of_gt h_R)]; exact sphere_subset_closedBall hw₀
    have hmaps : MapsTo f (ball c R) {(0 : ℂ)} := fun z hz => h_all z hz
    have hm := hmaps.closure_of_continuousOn (by rwa [closure_ball c (ne_of_gt h_R)]) hw₀_cl
    simpa [closure_singleton] using hm
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    (fun z hz => analyticAt_of_mem_ball_of_closedBall_path h_f hz)
    (Metric.isConnected_ball h_R).isPreconnected hw h_a
    (fun h => hfw (analyticOrderAt_eq_top.mp h).self_of_nhds)

/--
[factorization_on_ball](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
@[path]
private lemma factorization_on_ball_path
  {f : ℂ → ℂ}
  {a : ℂ}
-- given
  (h_a : AnalyticAt ℂ f a)
  (h_ne_top : analyticOrderAt f a ≠ ⊤) :
-- imply
  ∃ g : ℂ → ℂ, ∃ ε : ℝ, ε > 0 ∧ g a ≠ 0 ∧ (∀ z, dist z a < ε → f z = (z - a) ^ analyticOrderNatAt f a * g z) ∧ (∀ z, dist z a < ε → g z ≠ 0) ∧ (∀ z, dist z a < ε → DifferentiableAt ℂ g z) := by
-- proof
  obtain ⟨g, hga, hgne, hfg⟩ := h_a.analyticOrderAt_ne_top.mp h_ne_top
  obtain ⟨ε₁, hε₁, hfg_ball⟩ := Metric.eventually_nhds_iff.mp hfg
  obtain ⟨ε₂, hε₂, hg_ne_ball⟩ := Metric.eventually_nhds_iff.mp
    (hga.continuousAt.eventually_ne hgne)
  obtain ⟨p, hp⟩ := hga
  obtain ⟨ε₃, hε₃, hg_diff_ball⟩ := Metric.eventually_nhds_iff.mp hp.eventually_differentiableAt
  refine ⟨g, min ε₁ (min ε₂ ε₃), by positivity, hgne, ?_, ?_, ?_⟩
  ·
    intro z hz
    have := hfg_ball (lt_of_lt_of_le hz (min_le_left _ _))
    simp only [smul_eq_mul] at this; exact this
  ·
    intro z hz
    exact hg_ne_ball (lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_left _ _)))
  ·
    intro z hz
    exact hg_diff_ball (lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_right _ _)))

/--
[rouche_integral_eq_of_differentiableOn](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
@[path]
private lemma rouche_integral_eq_of_differentiableOn_path
  {c : ℂ}
  {R : ℝ}
  {f g : ℂ → ℂ}
-- given
  (h_R : R > 0)
  (h_f : ∀ z ∈ closedBall c R, DifferentiableAt ℂ f z)
  (h_g : ∀ z ∈ closedBall c R, DifferentiableAt ℂ g z)
  (h_bound : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖)
  (h_f_int : CircleIntegrable (logDeriv f) c R)
  (h_g_int : CircleIntegrable (logDeriv g) c R) :
-- imply
  (2 * ↑Real.pi * I)⁻¹ * circleIntegral (fun z => logDeriv g z) c R = (2 * ↑Real.pi * I)⁻¹ * circleIntegral (fun z => logDeriv f z) c R :=
-- proof
  rouche_integral_eq_path h_R h_f h_g h_bound h_f_int h_g_int

/--
[residue_eq_of_differentiableOn_annulus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
public abbrev residue_eq_of_differentiableOn_annulus
  {a : ℂ}
  {r R : ℝ}
  {f : ℂ → ℂ}
  {s : Set ℂ}
  (hr : 0 < r)
  (hle : r ≤ R)
  (hs : s.Countable)
  (hc : ContinuousOn f (closedBall a R \ ball a r))
  (hd : ∀ z ∈ (ball a R \ closedBall a r) \ s, DifferentiableAt ℂ f z) :
  residue f a R = residue f a r :=
  main hr hle hs hc hd

/--
[residue_eq_of_differentiableOn_annulus'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
public abbrev residue_eq_of_differentiableOn_annulus'
  {a : ℂ}
  {r R : ℝ}
  {f : ℂ → ℂ}
  (hr : 0 < r)
  (hle : r ≤ R)
  (hc : ContinuousOn f (closedBall a R \ ball a r))
  (hd : ∀ z ∈ ball a R \ closedBall a r, DifferentiableAt ℂ f z) :
  residue f a R = residue f a r :=
  residue_eq_of_differentiableOn_annulus_alt_path hr hle hc hd

/--
[circleIntegral.integral_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
public abbrev circleIntegral.integral_neg
  {f : ℂ → ℂ}
  {c : ℂ}
  {R : ℝ} :
  circleIntegral (fun z => -f z) c R = -circleIntegral (fun z => f z) c R :=
  circleIntegral_integral_neg_path (f := f) (c := c) (R := R)

/--
[principal_part_integral_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
public abbrev principal_part_integral_eq
  {c : ℂ}
  {R : ℝ}
  {a₀ : ℂ}
  {r₀ : ℝ}
  {f : ℂ → ℂ}
  (hR : 0 < R)
  (_ : a₀ ∈ ball c R)
  (hr₀ : 0 < r₀)
  (hrd₀ : closedBall a₀ r₀ ⊆ ball c R)
  (hf_cont : ContinuousOn f (sphere a₀ r₀)) :
  circleIntegral (fun z => (2 * ↑Real.pi * I)⁻¹ * circleIntegral (fun w => (w - z)⁻¹ * f w) a₀ r₀) c R =
    -circleIntegral (fun w => f w) a₀ r₀ :=
  principal_part_integral_eq_path (c := c) (R := R) (a₀ := a₀) (r₀ := r₀) (f := f)
    hR hr₀ hrd₀ hf_cont

/--
[logDeriv_sub_zpow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
public abbrev logDeriv_sub_zpow
  {b : ℂ}
  {n : ℤ}
  {z : ℂ}
  (hz : z ≠ b) :
  logDeriv (fun x => (x - b) ^ n) z = n / (z - b) :=
  logDeriv_sub_zpow_path (b := b) (n := n) (z := z) hz

/--
[logDeriv_zero_decomposition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
public abbrev logDeriv_zero_decomposition
  {a : ℂ}
  {ε : ℝ}
  {f : ℂ → ℂ}
  {n : ℕ}
  {g : ℂ → ℂ}
  (hε : 0 < ε)
  (hg_hol : ∀ z ∈ closedBall a ε, DifferentiableAt ℂ g z)
  (hg_ne : ∀ z ∈ sphere a ε, g z ≠ 0)
  (hf_nhds : ∀ z ∈ sphere a ε, ∀ᶠ w in 𝓝 z, f w = (w - a) ^ n * g w) :
  EqOn (logDeriv f) (fun z => (n : ℂ) / (z - a) + logDeriv g z) (sphere a ε) :=
  logDeriv_zero_decomposition_path (a := a) (ε := ε) (f := f) (n := n) (g := g)
    hε hg_hol hg_ne hf_nhds

/--
[logDeriv_pole_decomposition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
public abbrev logDeriv_pole_decomposition
  {b : ℂ}
  {ε : ℝ}
  {f : ℂ → ℂ}
  {k : ℕ}
  {g : ℂ → ℂ}
  (hε : 0 < ε)
  (hg_hol : ∀ z ∈ closedBall b ε, DifferentiableAt ℂ g z)
  (hg_ne : ∀ z ∈ sphere b ε, g z ≠ 0)
  (hf_eq : ∀ z ∈ sphere b ε, ∀ᶠ w in 𝓝 z, f w = Inv.inv ((w - b) ^ k) * g w) :
  EqOn (logDeriv f) (fun z => -(k : ℂ) / (z - b) + logDeriv g z) (sphere b ε) :=
  logDeriv_pole_decomposition_path (b := b) (ε := ε) (f := f) (k := k) (g := g)
    hε hg_hol hg_ne hf_eq

/--
[circleIntegral_logDeriv_eq_zero_of_image_in_unit_ball](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
public abbrev circleIntegral_logDeriv_eq_zero_of_image_in_unit_ball
  {c : ℂ}
  {R : ℝ}
  {ψ : ℂ → ℂ}
  (hR : 0 < R)
  (hψ_diff : ∀ z ∈ sphere c R, DifferentiableAt ℂ ψ z)
  (_ : ContinuousOn ψ (sphere c R))
  (hψ_bound : ∀ z ∈ sphere c R, ‖ψ z - 1‖ < 1) :
  circleIntegral (fun z => logDeriv ψ z) c R = 0 :=
  circleIntegral_logDeriv_eq_zero_of_image_in_unit_ball_path
    (c := c) (R := R) (ψ := ψ) hR hψ_diff hψ_bound

/--
[rouche_integral_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
public abbrev rouche_integral_eq
  {c : ℂ}
  {R : ℝ}
  {f g : ℂ → ℂ}
  (hR : 0 < R)
  (hf_diff : ∀ z ∈ closedBall c R, DifferentiableAt ℂ f z)
  (hg_diff : ∀ z ∈ closedBall c R, DifferentiableAt ℂ g z)
  (hbound : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖)
  (hf_int : CircleIntegrable (logDeriv f) c R)
  (hg_int : CircleIntegrable (logDeriv g) c R) :
  (2 * ↑Real.pi * I)⁻¹ * circleIntegral (fun z => logDeriv g z) c R =
    (2 * ↑Real.pi * I)⁻¹ * circleIntegral (fun z => logDeriv f z) c R :=
  rouche_integral_eq_path (c := c) (R := R) (f := f) (g := g)
    hR hf_diff hg_diff hbound hf_int hg_int

/--
[analyticAt_of_mem_ball_of_closedBall](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
public abbrev analyticAt_of_mem_ball_of_closedBall
  {c : ℂ}
  {R : ℝ}
  {f : ℂ → ℂ}
  {a : ℂ}
  (hf : ∀ z ∈ closedBall c R, DifferentiableAt ℂ f z)
  (ha : a ∈ ball c R) :
  AnalyticAt ℂ f a :=
  analyticAt_of_mem_ball_of_closedBall_path (c := c) (R := R) (f := f) (a := a) hf ha

/--
[analyticOrderAt_ne_top_in_ball](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
public abbrev analyticOrderAt_ne_top_in_ball
  {c : ℂ}
  {R : ℝ}
  {f : ℂ → ℂ}
  {a : ℂ}
  (hR : 0 < R)
  (hf : ∀ z ∈ closedBall c R, DifferentiableAt ℂ f z)
  (hf_ne : ∀ z ∈ sphere c R, f z ≠ 0)
  (ha : a ∈ ball c R) :
  analyticOrderAt f a ≠ ⊤ :=
  analyticOrderAt_ne_top_in_ball_path (c := c) (R := R) (f := f) (a := a)
    hR hf hf_ne ha

/--
[factorization_on_ball](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
public abbrev factorization_on_ball
  {f : ℂ → ℂ}
  {a : ℂ}
  (ha : AnalyticAt ℂ f a)
  (h_ne_top : analyticOrderAt f a ≠ ⊤) :
  ∃ g : ℂ → ℂ, ∃ ε : ℝ, 0 < ε ∧ g a ≠ 0 ∧
    (∀ z, dist z a < ε → f z = (z - a) ^ analyticOrderNatAt f a * g z) ∧
    (∀ z, dist z a < ε → g z ≠ 0) ∧
    (∀ z, dist z a < ε → DifferentiableAt ℂ g z) :=
  factorization_on_ball_path (f := f) (a := a) ha h_ne_top

/--
[rouche_integral_eq_of_differentiableOn](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture14.lean)
-/
public abbrev rouche_integral_eq_of_differentiableOn
  {c : ℂ}
  {R : ℝ}
  {f g : ℂ → ℂ}
  (hR : 0 < R)
  (hf : ∀ z ∈ closedBall c R, DifferentiableAt ℂ f z)
  (hg : ∀ z ∈ closedBall c R, DifferentiableAt ℂ g z)
  (hbound : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖f z‖)
  (hf_int : CircleIntegrable (logDeriv f) c R)
  (hg_int : CircleIntegrable (logDeriv g) c R) :
  (2 * ↑Real.pi * I)⁻¹ * circleIntegral (fun z => logDeriv g z) c R =
    (2 * ↑Real.pi * I)⁻¹ * circleIntegral (fun z => logDeriv f z) c R :=
  rouche_integral_eq_of_differentiableOn_path (c := c) (R := R) (f := f) (g := g)
    hR hf hg hbound hf_int hg_int


-- created on 2026-10-23
-- updated on 2026-12-21
