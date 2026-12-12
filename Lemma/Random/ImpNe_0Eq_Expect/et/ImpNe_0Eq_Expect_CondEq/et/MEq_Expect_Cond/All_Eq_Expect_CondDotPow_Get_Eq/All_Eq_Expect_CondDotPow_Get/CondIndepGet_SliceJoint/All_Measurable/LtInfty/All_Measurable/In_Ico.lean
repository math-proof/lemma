import Lemma.Random.FunctionNe_0Eq_Expect_Cond.et.FunctionNe_0Eq_Expect_CondAdd_Eq.et.MEq_Expect_CondAdd.MEqExpect_CondDotPow_IdGet_SliceAdd_1.All_Eq_Expect_CondDotPow_Get_Slice_Eq.All_Eq_Expect_CondDotPow_Get_Slice.All_Measurable.LtGet_Abs_Infty.All_Measurable.In_Ico1
import Lemma.Random.Expect_Cond.ae.Expect_Cond.CondIndep.IntegrableCirc.Measurable.Measurable
open MeasureTheory ProbabilityTheory Random


/--
Bellman equations with a finite state space and a general (e.g. continuous) action space, with the Markov property
stated as conditional independence: given `s[t+1]`, the future reward path `r[t+1:]` is independent of `(s[t], a[t])`
(`h₄ : r[t + 1:] ⟂ᵢ[π] (s t, a t) | s (t + 1)`, Mathlib's `CondIndepFun`, which needs `StandardBorelSpace Ω`).
Corollary of
`Random.FunctionNe_0Eq_Expect_Cond.et.FunctionNe_0Eq_Expect_CondAdd_Eq.et.MEq_Expect_CondAdd.MEqExpect_CondDotPow_IdGet_SliceAdd_1.All_Eq_Expect_CondDotPow_Get_Slice_Eq.All_Eq_Expect_CondDotPow_Get_Slice.All_Measurable.LtGet_Abs_Infty.All_Measurable.In_Ico1`,
whose `h₆` (`𝔼[… | s t, a t, s (t + 1)] =ᵐ 𝔼[… | s (t + 1)]`) follows from conditional independence by
`Random.Expect_Cond.ae.Expect_Cond.CondIndep.IntegrableCirc.Measurable.Measurable`
(as in `Random.MEq_Expect_Cond_Get.et.MEq_Expect_CondAdd_Mul_Get_Add_1Get.et.MEq_Expect.All_Eq_Expect_CondDotPow_IdGet_Slice_Get.All_Eq_Expect.CondIndepGet_SliceAdd_1JointGetS.LtGetSup_Abs_Infty.All_Measurable.In_Ico01`).
The `V`-identities are read off on atoms of `s t` with positive mass; the `Q`-identity stays almost sure.
-/
@[path]
private lemma main
  [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
  [Nonempty S] [StandardBorelSpace S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {s : ℕ → Ω → S}
  {a : ℕ → Ω → A}
  {r : ℕ → Ω → ℝ}
  {γ : ℝ}
  {t : ℕ}
  {Q : ℕ → S → A → ℝ}
  {V : ℕ → S → ℝ}
-- given
  (h₀ : γ ∈ Set.Ico 0 1)
  (h₁ : ∀ t, Measurable (r t, s t, a t)) -- joint random variables r, s, a
  (h₂ : sup[t, ω] |r t ω| < ∞)
  (h₃ : ∀ t x, Measurable (Q t x))
  (h₄ : r[t + 1:] ⟂ᵢ[π] (s t, a t) | s (t + 1))
  (h₅ : ∀ t, Q t (s t) (a t) =ᵐ[π] 𝔼[r: π]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ r[t:] | s t, a t))
  (h₆ : ∀ t («\sf{s}» : ℕ → S), V t («\sf{s}» t) = 𝔼[r: π]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ r[t:] | s t = «\sf{s}» t))
  («\sf{s}» : ℕ → S) :
-- imply
  (π (s t ⁻¹' {«\sf{s}» t}) ≠ 0 →
      V t («\sf{s}» t) = 𝔼[a: π](Q t («\sf{s}» t) (a t) | s t = «\sf{s}» t)) ∧
    (π (s t ⁻¹' {«\sf{s}» t}) ≠ 0 →
      V t («\sf{s}» t) = 𝔼[r, s: π](r t + γ * V (t + 1) (s (t + 1)) | s t = «\sf{s}» t)) ∧
    Q t (s t) (a t) =ᵐ[π] 𝔼[r, s: π](r t + γ * V (t + 1) (s (t + 1)) | s t, a t) := by
-- proof
  have hrm : ∀ n, Measurable (r n) := fun n ↦ (Random.Measurable.Measurable.of.MeasurableJoint (h₁ n)).1
  have hsm : ∀ n, Measurable (s n) := fun n ↦
    (Random.Measurable.Measurable.of.MeasurableJoint (Random.Measurable.Measurable.of.MeasurableJoint (h₁ n)).2).1
  have ham : ∀ n, Measurable (a n) := fun n ↦
    (Random.Measurable.Measurable.of.MeasurableJoint (Random.Measurable.Measurable.of.MeasurableJoint (h₁ n)).2).2
  -- the Markov property `h₆` of the general lemma, from conditional independence
  refine FunctionNe_0Eq_Expect_Cond.et.FunctionNe_0Eq_Expect_CondAdd_Eq.et.MEq_Expect_CondAdd.MEqExpect_CondDotPow_IdGet_SliceAdd_1.All_Eq_Expect_CondDotPow_Get_Slice_Eq.All_Eq_Expect_CondDotPow_Get_Slice.All_Measurable.LtGet_Abs_Infty.All_Measurable.In_Ico1
    h₀ h₁ h₂ h₃ h₅ h₆ ?_ «\sf{s}»
  have hF : Measurable (Expectation.asRV r[t + 1:]) := Measurable.of_eval fun k ↦ hrm (t + 1 + k)
  have hg : Measurable fun p : ℕ → ℝ ↦ (γ ^ (id : ℕ → ℕ)) ⬝ᵥ p :=
    Measurable.tsum fun k ↦ (measurable_pi_apply k).const_mul _
  obtain ⟨R, hR⟩ := id h₂
  have hr : ∀ t ω, |r t ω| ≤ R := fun t ω ↦ hR (Set.mem_range_self (t, ω))
  have hb : ∀ ω k, ‖γ ^ k * r (t + 1 + k) ω‖ ≤ γ ^ k * |R| := fun ω k ↦ by
    rw [norm_mul, norm_pow, Real.norm_of_nonneg h₀.1, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hr _ _).trans (le_abs_self R)) (pow_nonneg h₀.1 k)
  have hgeo := (hasSum_geometric_of_lt_one h₀.1 h₀.2).mul_right |R|
  have hint : Integrable (fun ω ↦ (γ ^ (id : ℕ → ℕ)) ⬝ᵥ Expectation.asRV r[t + 1:] ω) π :=
    Integrable.of_bound (hg.comp hF).aestronglyMeasurable ((1 - γ)⁻¹ * |R|)
      (Filter.Eventually.of_forall fun ω ↦ tsum_of_norm_bounded hgeo (hb ω))
  have h := Expect_Cond.ae.Expect_Cond.CondIndep.IntegrableCirc.Measurable.Measurable
    (a := (s t, a t))
    hg
    (hF.prodMk ((Random.MeasurableJoint.of.Measurable.Measurable (hsm t) (ham t)).prodMk (hsm (t + 1))))
    hint h₄
  -- repack the conditioning `((s t, a t), s (t + 1))` as `(s t, (a t, s (t + 1)))`
  have hσ : MeasurableSpace.comap ((s t, a t), s (t + 1)) inferInstance =
      MeasurableSpace.comap (s t, a t, s (t + 1)) inferInstance := by
    apply le_antisymm
    ·
      apply Measurable.comap_le
      exact (show Measurable fun p : S × A × S ↦ ((p.1, p.2.1), p.2.2) by fun_prop).comp
        (comap_measurable (s t, a t, s (t + 1)))
    ·
      apply Measurable.comap_le
      exact (show Measurable fun p : (S × A) × S ↦ (p.1.1, p.1.2, p.2) by fun_prop).comp
        (comap_measurable ((s t, a t), s (t + 1)))
  show π[(fun ω ↦ (γ ^ (id : ℕ → ℕ)) ⬝ᵥ Expectation.asRV r[t + 1:] ω) |
      MeasurableSpace.comap (s t, a t, s (t + 1)) inferInstance] =ᵐ[π]
    π[(fun ω ↦ (γ ^ (id : ℕ → ℕ)) ⬝ᵥ Expectation.asRV r[t + 1:] ω) | MeasurableSpace.comap (s (t + 1)) inferInstance]
  rwa [← hσ]


-- created on 2023-03-28
-- updated on 2026-12-11
