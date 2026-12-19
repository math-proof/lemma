module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
public import Theorem.Analysis.ODE.MaximalSolution.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[explicitEuler_hasDerivAt_velocity](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E}
  {x : ℝ → E}
  {t : ℝ}
-- given
  (h_f : ContDiff ℝ 2 f.uncurry)
  (h_x : HasDerivAt x (f t (x t)) t) :
-- imply
  HasDerivAt (fun s ↦ f s (x s))
    (fderiv ℝ f.uncurry (t, x t) (1, f t (x t))) t := by
-- proof
  have hinner : HasDerivAt (fun s : ℝ ↦ (s, x s)) (1, f t (x t)) t :=
    (hasDerivAt_id t).prodMk h_x
  simpa [Function.comp_def] using
    ((h_f.differentiable (by norm_num) (t, x t)).hasFDerivAt.comp_hasDerivAt t hinner)

/--
[explicitEuler_velocity_lipschitz](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
@[path]
private lemma explicitEuler_velocity_lipschitz_path
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E}
  {t₀ T : ℝ}
  {x : ℝ → E}
-- given
  (h_T : t₀ ≤ T)
  (h_f : ContDiff ℝ 2 f.uncurry)
  (h_x : ∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f t (x t)) t) :
-- imply
  ∃ M : ℝ, M ≥ 0 ∧ ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc t₀ T,
    ‖f s (x s) - f t (x t)‖ ≤ M * ‖s - t‖ := by
-- proof
  let φ (s : ℝ) : E := f s (x s)
  let d (s : ℝ) : E := fderiv ℝ f.uncurry (s, x s) (1, φ s)
  have hxcont : ContinuousOn x (Set.Icc t₀ T) := fun s hs ↦
    (h_x s hs).continuousAt.continuousWithinAt
  have hpcont : ContinuousOn (fun s : ℝ ↦ (s, x s)) (Set.Icc t₀ T) :=
    continuousOn_id.prodMk hxcont
  have hφcont : ContinuousOn φ (Set.Icc t₀ T) := by
    simpa [φ, Function.comp_def] using h_f.continuous.comp_continuousOn hpcont
  have hvcont : ContinuousOn (fun s : ℝ ↦ ((1 : ℝ), φ s)) (Set.Icc t₀ T) :=
    continuousOn_const.prodMk hφcont
  have hdcont : ContinuousOn d (Set.Icc t₀ T) := by
    simpa [d, Function.comp_def] using
      (h_f.continuous_fderiv_apply (by norm_num)).comp_continuousOn (hpcont.prodMk hvcont)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdcont
  have hM0 : M ≥ 0 := (norm_nonneg (d t₀)).trans (hM t₀ ⟨le_rfl, h_T⟩)
  refine ⟨M, hM0, ?_⟩
  intro s hs t ht
  have hderiv : ∀ u ∈ Set.Icc t₀ T,
    HasDerivWithinAt φ (d u) (Set.Icc t₀ T) u := fun u hu ↦ by
    exact (main h_f (h_x u hu)).hasDerivWithinAt
  simpa [φ] using
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hM (convex_Icc t₀ T) ht hs)

/--
[exists_explicitEuler_localTruncationError_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
time interval.
-/
@[path]
private lemma exists_explicitEuler_localTruncationError_le_path
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E}
  {t₀ T : ℝ}
  {x : ℝ → E}
-- given
  (h_T : t₀ < T)
  (h_f : ContDiff ℝ 2 f.uncurry)
  (h_x : ∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f t (x t)) t) :
-- imply
  ∃ C : ℝ, C ≥ 0 ∧ ∀ h ∈ Set.Ioc 0 (T - t₀),
    ∀ t ∈ Set.Icc t₀ T, t + h ≤ T →
      ‖x (t + h) - (x t + h • f t (x t))‖ ≤ C * h² := by
-- proof
  obtain ⟨M, hM0, hM⟩ := explicitEuler_velocity_lipschitz_path h_T.le h_f h_x
  refine ⟨M, hM0, ?_⟩
  intro h hh t ht hth
  let φ (s : ℝ) : E := f s (x s)
  let r (s : ℝ) : E := x s - (x t + (s - t) • φ t)
  have hseg : Set.Icc t (t + h) ⊆ Set.Icc t₀ T := by
    intro s hs
    exact ⟨ht.1.trans hs.1, hs.2.trans hth⟩
  have hrderiv : ∀ s ∈ Set.Icc t (t + h),
    HasDerivWithinAt r (φ s - φ t) (Set.Icc t (t + h)) s := by
    intro s hs
    have hlinear : HasDerivAt (fun u : ℝ ↦ (u - t) • φ t) (φ t) s := by
      simpa using ((hasDerivAt_id s).sub_const t).smul_const (φ t)
    have hsum : HasDerivAt (fun u : ℝ ↦ x t + (u - t) • φ t) (φ t) s := by
      exact hlinear.const_add (x t)
    exact ((h_x s (hseg hs)).sub hsum).hasDerivWithinAt
  have hrbound : ∀ s ∈ Set.Ico t (t + h), ‖φ s - φ t‖ ≤ M * h := by
    intro s hs
    calc
      _ ≤ M * ‖s - t‖ := hM s (hseg (Set.Ico_subset_Icc_self hs)) t ht
      _ ≤ M * h := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        gcongr
        linarith [hs.2]
  have hr := norm_image_sub_le_of_norm_deriv_le_segment' hrderiv hrbound
    (t + h) (Set.right_mem_Icc.mpr (by linarith [hh.1]))
  simpa [r, φ, pow_two, mul_assoc] using hr

/--
[explicitEuler_exists_solution](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
@[path]
private lemma explicitEuler_exists_solution_path
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E}
  {t₀ T : ℝ}
  {L : NNReal}
-- given
  (x₀ : E)
  (h_T : t₀ < T)
  (h_f : ContDiff ℝ 2 f.uncurry)
  (h_lip : ∀ t ∈ Set.Icc t₀ T, LipschitzWith L (f t)) :
-- imply
  ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f t (x t)) t := by
-- proof
  let g : ℝ → E → E := fun t y ↦ f (max t₀ (min t T)) y
  have hgcont : Continuous g.uncurry := by
    have hp : Continuous (fun p : ℝ × E ↦ (max t₀ (min p.1 T), p.2)) := by
      fun_prop
    change Continuous (fun p : ℝ × E ↦ f (max t₀ (min p.1 T)) p.2)
    exact h_f.continuous.comp hp
  have hglip : ∀ t, LipschitzWith L (g t) := by
    intro t
    apply h_lip
    exact ⟨le_max_left _ _, max_le h_T.le (min_le_right _ _)⟩
  obtain ⟨x, hx, _⟩ :=
    ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      g t₀ x₀ L hgcont hglip
  refine ⟨x, hx.1, ?_⟩
  intro t ht
  simpa [g, min_eq_left ht.2, max_eq_right ht.1] using hx.2 t

/--
[explicitEuler_error_step](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
@[path]
private lemma explicitEuler_error_step_path
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E}
  {t₀ T h C : ℝ}
  {L : NNReal}
  {x : ℝ → E}
  {X : ℕ → E}
  {k : ℕ}
-- given
  (h_h : h > 0)
  (h_lip : ∀ t ∈ Set.Icc t₀ T, LipschitzWith L (f t))
  (h_local : ∀ t ∈ Set.Icc t₀ T, t + h ≤ T →
    ‖x (t + h) - (x t + h • f t (x t))‖ ≤ C * h²)
  (h_X : ∀ n, X (n + 1) = X n + h • f (t₀ + (n : ℝ) * h) (X n))
  (h_k : ((k + 1 : ℕ) : ℝ) * h ≤ T - t₀) :
-- imply
  ‖X (k + 1) - x (t₀ + ((k + 1 : ℕ) : ℝ) * h)‖ ≤
    (1 + (L : ℝ) * h) * ‖X k - x (t₀ + (k : ℝ) * h)‖ + C * h² := by
-- proof
  let tk : ℝ := t₀ + (k : ℝ) * h
  have hkh : (k : ℝ) * h ≤ T - t₀ := calc
    _ ≤ ((k + 1 : ℕ) : ℝ) * h := by
      gcongr
      exact_mod_cast Nat.le_succ k
    _ ≤ T - t₀ := h_k
  have htk : tk ∈ Set.Icc t₀ T := by
    constructor
    ·
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h_h.le)
    ·
      dsimp [tk]
      linarith
  have hnext : t₀ + ((k + 1 : ℕ) : ℝ) * h = tk + h := by
    dsimp [tk]
    push_cast
    ring
  have htknext : tk + h ≤ T := by
    rw [← hnext]
    linarith
  have hfield : ‖f tk (X k) - f tk (x tk)‖ ≤ (L : ℝ) * ‖X k - x tk‖ := by
    simpa only [dist_eq_norm] using (h_lip tk htk).dist_le_mul (X k) (x tk)
  have hsmul : ‖h • (f tk (X k) - f tk (x tk))‖ ≤ h * ((L : ℝ) * ‖X k - x tk‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h_h]
    exact mul_le_mul_of_nonneg_left hfield h_h.le
  have herr : X (k + 1) - x (t₀ + ((k + 1 : ℕ) : ℝ) * h) =
      X k - x tk + h • (f tk (X k) - f tk (x tk)) - (x (tk + h) - (x tk + h • f tk (x tk))) := by
    rw [h_X k, hnext]
    dsimp [tk]
    module
  rw [herr]
  calc
    _ ≤ ‖X k - x tk + h • (f tk (X k) - f tk (x tk))‖ + ‖x (tk + h) - (x tk + h • f tk (x tk))‖ :=
      norm_sub_le _ _
    _ ≤ ‖X k - x tk‖ + ‖h • (f tk (X k) - f tk (x tk))‖ + C * h² := by
      gcongr
      · exact norm_add_le _ _
      · exact h_local tk htk htknext
    _ ≤ ‖X k - x tk‖ + h * ((L : ℝ) * ‖X k - x tk‖) + C * h² := by
      gcongr
    _ = (1 + (L : ℝ) * h) * ‖X k - x tk‖ + C * h² := by ring

/--
[explicit_euler_first_order_convergence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
@[path]
private lemma explicit_euler_first_order_convergence_path
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E}
  {t₀ T : ℝ}
  {x₀ : E}
  {L : NNReal}
-- given
  (h_T : t₀ < T)
  (h_f : ContDiff ℝ 2 f.uncurry)
  (h_lip : ∀ t ∈ Set.Icc t₀ T, LipschitzWith L (f t)) :
-- imply
  ∃ x : ℝ → E, x t₀ = x₀ ∧ (∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f t (x t)) t) ∧
    ∃ C : ℝ, ∀ h ∈ Set.Ioc 0 (T - t₀), ∀ X : ℕ → E, X 0 = x₀ →
    (∀ n, X (n + 1) = X n + h • f (t₀ + (n : ℝ) * h) (X n)) →
    ∀ n : ℕ, (n : ℝ) * h ≤ T - t₀ →
    ‖X n - x (t₀ + (n : ℝ) * h)‖ ≤ C * h := by
-- proof
  obtain ⟨x, hx0, hx⟩ := explicitEuler_exists_solution_path x₀ h_T h_f h_lip
  obtain ⟨C₁, hC₁0, hlocalAll⟩ :=
    exists_explicitEuler_localTruncationError_le_path h_T h_f hx
  let D : ℝ := T - t₀
  refine ⟨x, hx0, hx, C₁ * D * Real.exp ((L : ℝ) * D), ?_⟩
  intro h hh X hX0 hX n hn
  have hlocal : ∀ t ∈ Set.Icc t₀ T, t + h ≤ T →
    ‖x (t + h) - (x t + h • f t (x t))‖ ≤ C₁ * h² :=
    hlocalAll h hh
  let err (k : ℕ) : ℝ := ‖X k - x (t₀ + (k : ℝ) * h)‖
  let u (k : ℕ) : ℝ := if k ≤ n then err k else 0
  let c (_ : ℕ) : ℝ := (L : ℝ) * h
  let b (_ : ℕ) : ℝ := C₁ * h²
  have hu : ∀ k ≥ 0, u (k + 1) ≤ (1 + c k) * u k + b k := by
    intro k _
    if hk : k < n then
      have hkle : k ≤ n := hk.le
      have hk1le : k + 1 ≤ n := Nat.succ_le_iff.mpr hk
      have hkstep : ((k + 1 : ℕ) : ℝ) * h ≤ T - t₀ := calc
        _ ≤ (n : ℝ) * h := by
          apply mul_le_mul_of_nonneg_right _ hh.1.le
          exact_mod_cast hk1le
        _ ≤ T - t₀ := hn
      simp only [u, ite_eq_left hk1le, ite_eq_left hkle, c, b, err]
      exact explicitEuler_error_step_path hh.1 h_lip hlocal hX hkstep
    else
      have hnot : ¬k + 1 ≤ n := by omega
      have huk : 0 ≤ u k := by
        dsimp [u]
        split <;> simp_all [err]
      have hck : 0 ≤ 1 + c k := by
        exact add_nonneg zero_le_one (mul_nonneg L.2 hh.1.le)
      have hbk : 0 ≤ b k := by
        exact mul_nonneg hC₁0 (sq_nonneg h)
      rw [show u (k + 1) = 0 by simp [u, hnot]]
      exact add_nonneg (mul_nonneg hck huk) hbk
  have hc : ∀ k ≥ 0, 0 ≤ c k := by
    intro k _
    dsimp [c]
    exact mul_nonneg L.2 hh.1.le
  have hb : ∀ k ≥ 0, 0 ≤ b k := by
    intro k _
    dsimp [b]
    positivity
  have hgr := discrete_gronwall (u := u) (c := c) (b := b) (n₀ := 0)
    (by positivity) hu hc hb (Nat.zero_le n)
  have hgr' : err n ≤ (n : ℝ) * (C₁ * h²) * Real.exp ((n : ℝ) * ((L : ℝ) * h)) := by
    simpa [u, c, b, err, hX0, hx0] using hgr
  have hbase : (n : ℝ) * (C₁ * h²) ≤ C₁ * D * h := calc
    _ = C₁ * ((n : ℝ) * h) * h := by ring
    _ ≤ C₁ * D * h := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hC₁0) hh.1.le
  have hexp : (n : ℝ) * ((L : ℝ) * h) ≤ (L : ℝ) * D := calc
    _ = (L : ℝ) * ((n : ℝ) * h) := by ring
    _ ≤ (L : ℝ) * D := by
      exact mul_le_mul_of_nonneg_left hn L.2
  change err n ≤ C₁ * D * Real.exp ((L : ℝ) * D) * h
  calc
    _ ≤ (n : ℝ) * (C₁ * h²) * Real.exp ((n : ℝ) * ((L : ℝ) * h)) := hgr'
    _ ≤ C₁ * D * h * Real.exp ((L : ℝ) * D) := by
      apply mul_le_mul hbase (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le
      apply mul_nonneg (mul_nonneg hC₁0 _) hh.1.le
      dsimp [D]
      linarith
    _ = C₁ * D * Real.exp ((L : ℝ) * D) * h := by ring

/--
[explicit_euler_local_truncation_error](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
@[path]
private lemma explicit_euler_local_truncation_error_path
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E}
  {t₀ T : ℝ}
  {x₀ : E}
  {x : ℝ → E}
-- given
  (h_T : t₀ < T)
  (h_f : ContDiff ℝ 2 f.uncurry)
  (h_x0 : x t₀ = x₀)
  (h_x : ∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f t (x t)) t) :
-- imply
  ∃ C : ℝ, ∀ h ∈ Set.Ioc 0 (T - t₀), ∀ t ∈ Set.Icc t₀ T, t + h ≤ T →
    ‖x (t + h) - (x t + h • f t (x t))‖ ≤ C * h² := by
-- proof
  have hx0' : x t₀ = x₀ := h_x0
  obtain ⟨C, _, hC⟩ := exists_explicitEuler_localTruncationError_le_path h_T h_f h_x
  exact ⟨C, hC⟩

/--
[_root_.ODE.exists_explicitEuler_localTruncationError_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
@[path]
private lemma exists_explicitEuler_localTruncationError_le_eq_path
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E}
  {t₀ T : ℝ}
  {x : ℝ → E}
-- given
  (h_T : t₀ < T)
  (h_f : ContDiff ℝ 2 f.uncurry)
  (h_x : ∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f t (x t)) t) :
-- imply
  ∃ C : ℝ, C ≥ 0 ∧ ∀ h ∈ Set.Ioc 0 (T - t₀),
    ∀ t ∈ Set.Icc t₀ T, t + h ≤ T →
    ‖x (t + h) - (x t + h • f t (x t))‖ ≤ C * h² := by
-- proof
  apply exists_explicitEuler_localTruncationError_le_path h_T h_f h_x


/--
[explicitEuler_hasDerivAt_velocity](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
public abbrev MathlibExt.Analysis.ODE.ExplicitEulerWanted.explicitEuler_hasDerivAt_velocity
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} (hf : ContDiff ℝ 2 f.uncurry)
  {x : ℝ → E} {t : ℝ} (hx : HasDerivAt x (f t (x t)) t) :
  HasDerivAt (fun s ↦ f s (x s))
    (fderiv ℝ f.uncurry (t, x t) (1, f t (x t))) t :=
  main hf hx

/--
[explicitEuler_velocity_lipschitz](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
public abbrev MathlibExt.Analysis.ODE.ExplicitEulerWanted.explicitEuler_velocity_lipschitz
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {t₀ T : ℝ} (hT : t₀ ≤ T)
  (hf : ContDiff ℝ 2 f.uncurry) {x : ℝ → E}
  (hx : ∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f t (x t)) t) :
  ∃ M : ℝ, M ≥ 0 ∧ ∀ s ∈ Set.Icc t₀ T, ∀ t ∈ Set.Icc t₀ T,
    ‖f s (x s) - f t (x t)‖ ≤ M * ‖s - t‖ :=
  explicitEuler_velocity_lipschitz_path hT hf hx

/--
[exists_explicitEuler_localTruncationError_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
time interval.
-/
public abbrev _root_.ODE.exists_explicitEuler_localTruncationError_le
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : ℝ → E → E) (t₀ T : ℝ) (hT : t₀ < T)
  (hf : ContDiff ℝ 2 f.uncurry)
  (x : ℝ → E) (hx : ∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f t (x t)) t) :
  ∃ C : ℝ, C ≥ 0 ∧ ∀ h ∈ Set.Ioc 0 (T - t₀),
    ∀ t ∈ Set.Icc t₀ T, t + h ≤ T →
      ‖x (t + h) - (x t + h • f t (x t))‖ ≤ C * h² :=
  exists_explicitEuler_localTruncationError_le_path hT hf hx

/--
[explicitEuler_exists_solution](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
public abbrev MathlibExt.Analysis.ODE.ExplicitEulerWanted.explicitEuler_exists_solution
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (f : ℝ → E → E) (t₀ T : ℝ) (x₀ : E) (L : NNReal)
  (hT : t₀ < T) (hf : ContDiff ℝ 2 f.uncurry)
  (hlip : ∀ t ∈ Set.Icc t₀ T, LipschitzWith L (f t)) :
  ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f t (x t)) t :=
  explicitEuler_exists_solution_path x₀ hT hf hlip

/--
[explicitEuler_error_step](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
public abbrev MathlibExt.Analysis.ODE.ExplicitEulerWanted.explicitEuler_error_step
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {t₀ T h C : ℝ} {L : NNReal}
  {x : ℝ → E} {X : ℕ → E} {k : ℕ}
  (hh : h > 0)
  (hlip : ∀ t ∈ Set.Icc t₀ T, LipschitzWith L (f t))
  (hlocal : ∀ t ∈ Set.Icc t₀ T, t + h ≤ T →
    ‖x (t + h) - (x t + h • f t (x t))‖ ≤ C * h²)
  (hX : ∀ n, X (n + 1) = X n + h • f (t₀ + (n : ℝ) * h) (X n))
  (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T - t₀) :
  ‖X (k + 1) - x (t₀ + ((k + 1 : ℕ) : ℝ) * h)‖ ≤
    (1 + (L : ℝ) * h) * ‖X k - x (t₀ + (k : ℝ) * h)‖ + C * h² :=
  explicitEuler_error_step_path hh hlip hlocal hX hk

/--
[explicit_euler_first_order_convergence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
public abbrev MathlibExt.Analysis.ODE.ExplicitEulerWanted.explicit_euler_first_order_convergence
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E}
  {t₀ T : ℝ}
  {x₀ : E}
  {L : NNReal}
  (hT : t₀ < T)
  (hf : ContDiff ℝ 2 f.uncurry)
  (hlip : ∀ t ∈ Set.Icc t₀ T, LipschitzWith L (f t)) :
  ∃ x : ℝ → E, x t₀ = x₀ ∧ (∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f t (x t)) t) ∧
    ∃ C : ℝ, ∀ h ∈ Set.Ioc 0 (T - t₀), ∀ X : ℕ → E, X 0 = x₀ →
    (∀ n, X (n + 1) = X n + h • f (t₀ + (n : ℝ) * h) (X n)) →
    ∀ n : ℕ, (n : ℝ) * h ≤ T - t₀ →
    ‖X n - x (t₀ + (n : ℝ) * h)‖ ≤ C * h :=
  explicit_euler_first_order_convergence_path hT hf hlip

/--
[explicit_euler_local_truncation_error](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
public abbrev MathlibExt.Analysis.ODE.ExplicitEulerWanted.explicit_euler_local_truncation_error
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E}
  {t₀ T : ℝ}
  {x₀ : E}
  {x : ℝ → E}
  (hT : t₀ < T)
  (hf : ContDiff ℝ 2 f.uncurry)
  (hx0 : x t₀ = x₀)
  (hx : ∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f t (x t)) t) :
  ∃ C : ℝ, ∀ h ∈ Set.Ioc 0 (T - t₀), ∀ t ∈ Set.Icc t₀ T, t + h ≤ T →
    ‖x (t + h) - (x t + h • f t (x t))‖ ≤ C * h² :=
  explicit_euler_local_truncation_error_path hT hf hx0 hx

/--
[_root_.ODE.exists_explicitEuler_localTruncationError_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/ExplicitEuler.lean)
-/
public abbrev _root_.ODE_exists_explicitEuler_localTruncationError_le_eq
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E}
  {t₀ T : ℝ}
  {x : ℝ → E}
  (hT : t₀ < T)
  (hf : ContDiff ℝ 2 f.uncurry)
  (hx : ∀ t ∈ Set.Icc t₀ T, HasDerivAt x (f t (x t)) t) :
  ∃ C : ℝ, C ≥ 0 ∧ ∀ h ∈ Set.Ioc 0 (T - t₀),
    ∀ t ∈ Set.Icc t₀ T, t + h ≤ T →
    ‖x (t + h) - (x t + h • f t (x t))‖ ≤ C * h² :=
  exists_explicitEuler_localTruncationError_le_eq_path hT hf hx


-- created on 2026-10-20
-- updated on 2026-12-19
