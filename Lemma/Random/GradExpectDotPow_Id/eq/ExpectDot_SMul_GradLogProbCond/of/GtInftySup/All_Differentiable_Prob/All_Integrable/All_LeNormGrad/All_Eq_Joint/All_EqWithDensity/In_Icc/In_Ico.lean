import Lemma.Random.GradExpectDotPow_Id.eq.ExpectDotFunSMul_GradLogProbCond.of.GtInftySup.All_Differentiable_Prob.All_Integrable.All_LeNormGrad.All_Eq_Joint.All_EqWithDensity.In_Ico
import Lemma.Random.Eq_SymmToDualTSum_SMulPow_Integral_SMulTSum_MulPow_FderivLogToRealProbCond.of.GtInftySup.All_Differentiable.AeAll_LeNormTSum_MulPow.All_Measurable.All_Eq_Joint.All_EqWithDensity1
import Lemma.Random.MEq_Clip.of.All_Eq.All_EqWithDensity
import Lemma.Random.NormClip.le.Abs_R
import Def.Data.List.List.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Theorem.Data.List.List
import Syntax.Order.Sup
import Instance.Analysis.Real.Numbers
import Class.Dynamics.PolicyTrajectory
import Instance.Dynamics.PolicyTrajectory
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Nat.FunctionNat
open MeasureTheory ProbabilityTheory PolicyGradient Filter Random Real Set
open scoped ENNReal.ToRealCoe
set_option maxHeartbeats 900000


private lemma ae_norm_residual
  [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
  [Nonempty 𝒮] [StandardBorelSpace 𝒮]
  [ReferenceMeasure 𝒜] [MeasurableSingletonClass 𝒜]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M] {γ : ℝ}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
  {R : ℝ}
  (hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1)
  (h₀ : γ ∈ Set.Ico 0 1)
  (h₁ : ∀ t, (· t) = (r t, s t, a t))
  (θ : Θ) :
  ∀ᵐ ω ∂(M θ), ∀ j,
    ‖r j ω + γ * M.V θ γ (j + 1) (s (j + 1) ω) - M.V θ γ j (s j ω)‖ ≤
      (2 / (1 - γ)) * |R| := by
  obtain rfl : r = fun t ω ↦ (ω t).1 :=
    funext₂ fun t ω ↦ (congrArg Prod.fst (congrFun (h₁ t) ω)).symm
  obtain rfl : s = fun t ω ↦ (ω t).2.1 :=
    funext₂ fun t ω ↦ (congrArg (·.2.1) (congrFun (h₁ t) ω)).symm
  obtain rfl : a = fun t ω ↦ (ω t).2.2 :=
    funext₂ fun t ω ↦ (congrArg (·.2.2) (congrFun (h₁ t) ω)).symm
  set r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ := fun t ω ↦ (ω t).1
  set s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮 := fun t ω ↦ (ω t).2.1
  set a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜 := fun t ω ↦ (ω t).2.2
  set BV : ℝ := (1 - γ)⁻¹ * |R|
  have hBV0 : 0 ≤ BV :=
    mul_nonneg (inv_nonneg.2 (le_of_lt (sub_pos.2 h₀.2))) (abs_nonneg _)
  have hrm : ∀ k, Measurable (r k) := fun k => Random.Measurable.of.All_Eq.fst h₁ k
  have hsm : ∀ k, Measurable (s k) := fun k => Random.Measurable.of.All_Eq.snd.fst h₁ k
  have hpR : Measurable (fun ω i => r i ω) := Measurable.of_eval hrm
  have hfGret : ∀ k, Measurable
      (fun integ : ℕ → ℝ => (γ ^ (id : ℕ → ℕ)) ⬝ᵥ integ[k:]) := fun k =>
    Measurable.tsum fun j => (measurable_pi_apply (k + j)).const_mul _
  have hr_bd : ∀ᵐ ω ∂(M θ), ∀ j, |r j ω| ≤ |R| := by
    have hcl : ∀ j,
        r j =ᵐ[M θ] fun ω => clip (ω j).1 (-R) R := fun j =>
      MEq_Clip.of.All_Eq.All_EqWithDensity h₁ (M := M) hR θ j
    have hcl' : ∀ᵐ ω ∂(M θ), ∀ j,
        r j ω = clip (ω j).1 (-R) R :=
      (ae_all_iff (ι := ℕ)).mpr hcl
    filter_upwards [hcl'] with ω hω j
    rw [hω j, ← Real.norm_eq_abs]
    exact NormClip.le.Abs_R (R := R) (ρ := (ω j).1)
  have hret_bd : ∀ᵐ ω ∂(M θ), ∀ k,
      ‖((γ ^ (id : ℕ → ℕ)) ⬝ᵥ (fun j => r j ω)[k:])‖ ≤ BV := by
    have hgeo := (hasSum_geometric_of_lt_one h₀.1 h₀.2).mul_right |R|
    filter_upwards [hr_bd] with ω hω k
    refine tsum_of_norm_bounded hgeo fun j => ?_
    have hid : (γ ^ (id : ℕ → ℕ)) j = γ ^ j := rfl
    have hslice : (fun i => r i ω)[k:] j = r (k + j) ω := rfl
    rw [hid, hslice, norm_mul, norm_pow, Real.norm_of_nonneg h₀.1, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hω (k + j)) (pow_nonneg h₀.1 j)
  have hret : ∀ k, Measurable fun ω : ℕ → ℝ × 𝒮 × 𝒜 =>
      (γ ^ (id : ℕ → ℕ)) ⬝ᵥ (fun j => r j ω)[k:] := fun k =>
    (hfGret k).comp hpR
  have hGi : ∀ k,
      Integrable (fun ω => (γ ^ (id : ℕ → ℕ)) ⬝ᵥ (fun j => r j ω)[k:]) (M θ) :=
    fun k =>
      Integrable.of_bound (hret k).aestronglyMeasurable BV
        (by filter_upwards [hret_bd] with ω hω; exact hω k)
  have hV_ae : ∀ k,
      (fun ω => M.V θ γ k (s k ω)) =ᵐ[M θ]
        Expectation.condSigma (M θ) (fun ω i => r i ω) (s k)
          (fun integ => (γ ^ (id : ℕ → ℕ)) ⬝ᵥ integ[k:]) := fun k => by
    have hcomp :=
      Expectation.condEval_comp_ae_eq_condSigma
        (x := fun ω i => r i ω) (y := s k)
        (f := fun integ => (γ ^ (id : ℕ → ℕ)) ⬝ᵥ integ[k:])
        hpR.aemeasurable (hsm k) (hfGret k).stronglyMeasurable (hGi k)
    filter_upwards [hcomp] with ω hω
    exact hω
  have hVbd : ∀ᵐ ω ∂(M θ), ∀ k, |M.V θ γ k (s k ω)| ≤ BV := by
    have hcond : ∀ k, ∀ᵐ ω ∂(M θ),
        |Expectation.condSigma (M θ) (fun ω i => r i ω) (s k)
          (fun integ => (γ ^ (id : ℕ → ℕ)) ⬝ᵥ integ[k:]) ω| ≤ BV := fun k => by
      have hbd :=
        ae_bdd_norm_condExp_of_ae_bdd_norm
          (f := fun ω => (γ ^ (id : ℕ → ℕ)) ⬝ᵥ (fun i => r i ω)[k:])
          (m := MeasurableSpace.comap (s k) inferInstance)
          (by filter_upwards [hret_bd] with ω hω; exact hω k)
      filter_upwards [hbd] with ω h
      simpa [Expectation.condSigma, Real.norm_eq_abs] using h
    have hVeq := (ae_all_iff (ι := ℕ)).mpr hV_ae
    have hVnorm := (ae_all_iff (ι := ℕ)).mpr hcond
    filter_upwards [hVeq, hVnorm] with ω heq hnorm k
    rw [heq k]
    exact hnorm k
  have hB : (2 / (1 - γ)) * |R| = |R| + (1 + γ) * BV := by
    have hpos : 1 - γ ≠ 0 := (sub_pos.2 h₀.2).ne'
    simp [BV, div_eq_mul_inv, add_mul, mul_assoc]
    field_simp [hpos]
    ring
  filter_upwards [hr_bd, hVbd] with ω hr hv j
  rw [Real.norm_eq_abs]
  have hsum : |r j ω + γ * M.V θ γ (j + 1) (s (j + 1) ω) - M.V θ γ j (s j ω)| ≤
      |r j ω| + |γ * M.V θ γ (j + 1) (s (j + 1) ω)| + |M.V θ γ j (s j ω)| := by
    have h1 := abs_add_le (r j ω) (γ * M.V θ γ (j + 1) (s (j + 1) ω))
    have h2 : |r j ω + γ * M.V θ γ (j + 1) (s (j + 1) ω) - M.V θ γ j (s j ω)| ≤
        |r j ω + γ * M.V θ γ (j + 1) (s (j + 1) ω)| + |M.V θ γ j (s j ω)| := by
      simpa [sub_eq_add_neg, abs_neg] using
        abs_add_le (r j ω + γ * M.V θ γ (j + 1) (s (j + 1) ω)) (-M.V θ γ j (s j ω))
    exact h2.trans (add_le_add h1 le_rfl)
  have : |r j ω| + |γ * M.V θ γ (j + 1) (s (j + 1) ω)| + |M.V θ γ j (s j ω)| ≤
      |R| + (1 + γ) * BV := by
    have hγV : |γ * M.V θ γ (j + 1) (s (j + 1) ω)| ≤ γ * BV := by
      rw [abs_mul, abs_of_nonneg h₀.1]
      exact mul_le_mul_of_nonneg_left (hv (j + 1)) h₀.1
    have := add_le_add (add_le_add (hr j) hγV) (hv j)
    have hrew : γ * BV + BV = (1 + γ) * BV := by ring
    simpa [hrew, add_assoc] using this
  exact hsum.trans (this.trans_eq hB.symm)

/--
Generalized advantage estimation (Schulman et al., arXiv 1506.02438) for continuous actions:
with textbook `M.V θ γ t : 𝒮 → ℝ`, path-value `V_δ[t] δ k = M.V θ γ (t + k) (δ k)`, `ℓ ∈ [0, 1]`,
and score `∇ log ℙ(a[t] | s[t])`,
`∇𝔼[(γ ^ id) ⬝ᵥ r] = 𝔼[(γ ^ id) ⬝ᵥ fun t ↦ (((γ * ℓ) ^ id) ⬝ᵥ (r[t:] + γ • V_δ[t+1] s[t+1:] - V_δ[t] s[t:])) • ∇ log π]`.
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [ReferenceMeasure 𝒮] [MeasurableSingletonClass 𝒮]
  [Nonempty 𝒮] [StandardBorelSpace 𝒮]
  [μ : ReferenceMeasure 𝒜] [MeasurableSingletonClass 𝒜]
  {M : Model Θ 𝒮 𝒜} [hStoch : StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {θ : Θ}
  {γ ℓ : ℝ}
  {r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ}
  {s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮}
  {a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜}
  {R : ℝ}
-- given
  (h₀ : γ ∈ Set.Ico 0 1)
  (h₁ : ℓ ∈ Set.Icc 0 1)
  (hfactor : Model.IsConditionalProbability M r s a)
  (hπ : ∀ θ, Measurable (fun z : 𝒮 × 𝒜 => M.π θ z.1 z.2))
  (hVm : ∀ k, Measurable (M.V θ γ k))
  (h₂ : ∀ (t : ℕ) («\sf{s}» : ℕ → 𝒮) («\sf{a}» : ℕ → 𝒜),
    Differentiable ℝ (fun θ => (ℙ[M θ](a[t] = «\sf{a}»[t] | s[t] = «\sf{s}»[t]) : ℝ)))
  (h₃ : sup[x] (∫ u, sSup (Set.range fun θ => ‖∇[θ] (ℙ[M θ](a[0] = u | s[0] = x) : ℝ)‖) ∂μ.measure) < ∞)
  (hBdd : ∀ x u, BddAbove (Set.range fun θ => ‖∇[θ] (ℙ[M θ](a[0] = u | s[0] = x) : ℝ)‖))
  (hIntg : ∀ x, Integrable (fun u => sSup (Set.range fun θ => ‖∇[θ] (ℙ[M θ](a[0] = u | s[0] = x) : ℝ)‖)) μ.measure)
  (hφ : StronglyMeasurable
    (fun z : 𝒮 × 𝒜 => ∇[θ] Real.log (M.π θ z.1 z.2)))
  (hMs : sup[«\sf{s}» : ℕ → 𝒮, «\sf{a}» : ℕ → 𝒜]
    ‖∇[θ] (ℙ[M θ](a[0] = «\sf{a}»[0] | s[0] = «\sf{s}»[0]) : ℝ).log‖ < ∞)
  (hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1) :
-- imply
  letI : Model.IsPolicyTrajectory M r s a := hfactor.htr
  letI : Model.AbsContJointAS M a s := hfactor.haj
  have : ∀ θ', PSpace (M θ') (AsPathRV.path r) := fun _ =>
    PSpace_Path.of.All_PSpace (fun t => ⟨(Random.Measurable.of.All_Eq.fst (r := r) (s := s) (a := a) hfactor.htr.stage_eq t).aemeasurable⟩)
  have : PSpace (M θ) (AsPathRV.path s) :=
    PSpace_Path.of.All_PSpace (fun t => ⟨(Random.Measurable.of.All_Eq.snd.fst (r := r) (s := s) (a := a) hfactor.htr.stage_eq t).aemeasurable⟩)
  have : PSpace (M θ) (AsPathRV.path a) :=
    PSpace_Path.of.All_PSpace (fun t => ⟨(Random.Measurable.of.All_Eq.snd.snd (r := r) (s := s) (a := a) hfactor.htr.stage_eq t).aemeasurable⟩)
  let : MeasurableSpace Θ := borel Θ
  let V_δ : ℕ → (ℕ → 𝒮) → ℕ → ℝ := (fun t δ k => M.V θ γ (t + k) (δ k))
  ∇[θ] 𝔼[r: M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ r) =
    𝔼[r, s, a : M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ fun t ↦
        ((((γ * ℓ) ^ (id : ℕ → ℕ)) ⬝ᵥ (r[t:] + γ • V_δ[t + 1] s[t + 1:] - V_δ[t] s[t:])) •
        ∇[θ] (ℙ[M θ](a[t] | s[t]) : ℝ).log)) := by
-- proof
  obtain ⟨Ms, hMsb⟩ := id hMs
  have hMsle : ∀ («\sf{s}» : ℕ → 𝒮) («\sf{a}» : ℕ → 𝒜),
      ‖∇[θ] (ℙ[M θ](a[0] = «\sf{a}»[0] | s[0] = «\sf{s}»[0]) : ℝ).log‖ ≤ Ms :=
    fun «\sf{s}» «\sf{a}» => hMsb ⟨(«\sf{s}», «\sf{a}»), rfl⟩
  intro _ _ _ _ V_δ
  have hInst : ∀ θ' (t : ℕ), SinglePSpace (M θ') (fun ω => (a t ω, s t ω)) :=
    fun θ' t =>
      Model.IsPolicyTrajectory.singlePSpace_as (M := M) (r := r) (s := s) (a := a) θ' t
  -- `a` / `s` are still `ℕ →` here; after `set` they are plain functions and `a[0]` is not GetElem
  have hfe : ∀ sₜ aₜ,
      (fun θ => M.π θ sₜ aₜ) =
        (fun θ => (ℙ[M θ](a[0] = aₜ | s[0] = sₜ) : ℝ)) :=
    fun sₜ aₜ => funext fun θ' => by
      have : SinglePSpace (M θ') (fun ω => (a 0 ω, s 0 ω)) := hInst θ' 0
      exact hfactor.factor θ' 0 sₜ aₜ
  have h₂π : ∀ sₜ aₜ, Differentiable ℝ (fun θ => M.π θ sₜ aₜ) :=
    fun sₜ aₜ => (hfe sₜ aₜ).symm ▸ h₂ 0 (fun _ => sₜ) (fun _ => aₜ)
  have hnorm : ∀ sₜ aₜ,
      (fun θ => ‖∇[θ] M.π θ sₜ aₜ‖) =
        (fun θ => ‖∇[θ] (ℙ[M θ](a[0] = aₜ | s[0] = sₜ) : ℝ)‖) :=
    fun sₜ aₜ => funext fun θ =>
      congrArg (fun φ : Θ → ℝ => ‖gradient φ θ‖) (hfe sₜ aₜ)
  have h₃π : sup[sₜ] (∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.π θ sₜ aₜ‖) ∂μ.measure) < ∞ := by
    have hf :
        (fun sₜ => ∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] M.π θ sₜ aₜ‖) ∂μ.measure) =
          (fun sₜ => ∫ aₜ, sSup (Set.range fun θ => ‖∇[θ] (ℙ[M θ](a[0] = aₜ | s[0] = sₜ) : ℝ)‖) ∂μ.measure) :=
      funext fun sₜ =>
        congrArg (fun f => ∫ aₜ, f aₜ ∂μ.measure)
          (funext fun aₜ => congrArg (fun f => sSup (Set.range f)) (hnorm sₜ aₜ))
    simpa [hf] using h₃
  have hBddπ : ∀ sₜ aₜ, BddAbove (Set.range fun θ => ‖∇[θ] M.π θ sₜ aₜ‖) := by
    intro sₜ aₜ
    simpa [hnorm sₜ aₜ] using hBdd sₜ aₜ
  have hIntgπ : ∀ sₜ, Integrable (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.π θ sₜ aₜ‖)) μ.measure := by
    intro sₜ
    have hf :
        (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] M.π θ sₜ aₜ‖)) =
          (fun aₜ => sSup (Set.range fun θ => ‖∇[θ] (ℙ[M θ](a[0] = aₜ | s[0] = sₜ) : ℝ)‖)) :=
      funext fun aₜ => congrArg (fun f => sSup (Set.range f)) (hnorm sₜ aₜ)
    simpa [hf] using hIntg sₜ
  have hMspol : ∀ y u, ‖∇[θ] Real.log (M.π θ y u)‖ ≤ Ms := by
    intro y u
    have hfe : (fun θ' => Real.log (M.π θ' y u)) =
        (fun θ' => (ℙ[M θ'](a[0] = ((fun _ => u) : ℕ → 𝒜)[0] |
          s[0] = ((fun _ => y) : ℕ → 𝒮)[0]) : ℝ).log) :=
      funext fun θ' => by
        have : SinglePSpace (M θ') (fun ω => (a 0 ω, s 0 ω)) := hInst θ' 0
        exact congrArg Real.log (hfactor.factor θ' 0 y u)
    simpa [hfe] using hMsle (fun _ => y) (fun _ => u)
  obtain rfl : r = fun t ω ↦ (ω t).1 := funext₂ fun t ω ↦ (congrArg Prod.fst (congrFun (hfactor.htr.stage_eq t) ω)).symm
  obtain rfl : s = fun t ω ↦ (ω t).2.1 := funext₂ fun t ω ↦ (congrArg (·.2.1) (congrFun (hfactor.htr.stage_eq t) ω)).symm
  obtain rfl : a = fun t ω ↦ (ω t).2.2 := funext₂ fun t ω ↦ (congrArg (·.2.2) (congrFun (hfactor.htr.stage_eq t) ω)).symm
  set r : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → ℝ := fun t ω ↦ (ω t).1
  set s : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒮 := fun t ω ↦ (ω t).2.1
  set a : ℕ → (ℕ → ℝ × 𝒮 × 𝒜) → 𝒜 := fun t ω ↦ (ω t).2.2
  let : MeasurableSpace Θ := borel Θ
  let : BorelSpace Θ := ⟨rfl⟩
  have : ∀ θ', PSpace (M θ') (AsPathRV.path r) := fun _ =>
    PSpace_Path.of.All_PSpace (fun t => ⟨(Random.Measurable.of.All_Eq.fst hfactor.htr.stage_eq t).aemeasurable⟩)
  have : PSpace (M θ) (AsPathRV.path s) :=
    PSpace_Path.of.All_PSpace (fun t => ⟨(Random.Measurable.of.All_Eq.snd.fst hfactor.htr.stage_eq t).aemeasurable⟩)
  have : PSpace (M θ) (AsPathRV.path a) :=
    PSpace_Path.of.All_PSpace (fun t => ⟨(Random.Measurable.of.All_Eq.snd.snd hfactor.htr.stage_eq t).aemeasurable⟩)
  have hc : γ * ℓ ∈ Set.Ico 0 1 :=
    ⟨mul_nonneg h₀.1 h₁.1, (mul_le_of_le_one_right h₀.1 h₁.2).trans_lt h₀.2⟩
  -- parent / Integral_SMul still take the dual (`fderiv`) form of the score
  have hφ' : StronglyMeasurable
    (fun z : 𝒮 × 𝒜 => fderiv ℝ (fun θ' => Real.log (M.π θ' z.1 z.2)) θ) := by
    simpa [gradient] using
      (InnerProductSpace.toDual ℝ Θ).continuous.comp_stronglyMeasurable hφ
  have hMs' : ∀ y u,
    ‖fderiv ℝ (fun θ' => Real.log (M.π θ' y u)) θ‖ ≤ Ms := fun y u => by
    simpa [gradient, LinearIsometryEquiv.norm_map] using hMspol y u
  set ψ : 𝒮 → 𝒜 → Θ →L[ℝ] ℝ := fun y u =>
    fderiv ℝ (fun θ' => Real.log (M.π θ' y u)) θ
  have hψ : StronglyMeasurable (Function.uncurry ψ) := hφ'
  have hmeas : ∀ k, Measurable fun ω : ℕ → ℝ × 𝒮 × 𝒜 =>
    (fun (s : ℕ → 𝒮) (_ : ℕ → 𝒜) (r : ℕ → ℝ) (k : ℕ) =>
        r k + γ * M.V θ γ (k + 1) (s (k + 1)) - M.V θ γ k (s k))
      (fun j => s j ω) (fun j => a j ω) (fun j => r j ω) k := fun k =>
    ((Random.Measurable.of.All_Eq.fst hfactor.htr.stage_eq k).add
      ((((hVm (k + 1))).comp
          (Random.Measurable.of.All_Eq.snd.fst hfactor.htr.stage_eq (k + 1))).const_mul γ)).sub
      (((hVm (k))).comp
        (Random.Measurable.of.All_Eq.snd.fst hfactor.htr.stage_eq k))
  have hδall := ae_norm_residual (M := M) hR h₀ hfactor.htr.stage_eq θ
  set B1 : ℝ := (2 / (1 - γ)) * |R|
  have hbd : ∀ c ∈ Set.Ico (0 : ℝ) 1, ∀ᵐ ω ∂(M θ), ∀ t,
    ‖∑' k, c ^ k * (r (t + k) ω + γ * M.V θ γ (t + k + 1) (s (t + k + 1) ω) -
      M.V θ γ (t + k) (s (t + k) ω))‖ ≤
      (1 - c)⁻¹ * B1 := fun c hc' => by
    have hgeo := (hasSum_geometric_of_lt_one hc'.1 hc'.2).mul_right B1
    filter_upwards [hδall] with ω h t
    have hs : Summable fun k : ℕ =>
        ‖c ^ k * (r (t + k) ω + γ * M.V θ γ (t + k + 1) (s (t + k + 1) ω) -
          M.V θ γ (t + k) (s (t + k) ω))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by
          rw [norm_mul, norm_pow, Real.norm_of_nonneg hc'.1]
          exact mul_le_mul_of_nonneg_left (h (t + k)) (pow_nonneg hc'.1 k))
        hgeo.summable
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    have hpt : ∀ k,
        ‖c ^ k * (r (t + k) ω + γ * M.V θ γ (t + k + 1) (s (t + k + 1) ω) -
          M.V θ γ (t + k) (s (t + k) ω))‖ ≤ c ^ k * B1 := fun k => by
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hc'.1]
      exact mul_le_mul_of_nonneg_left (h (t + k)) (pow_nonneg hc'.1 k)
    have htendB : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, c ^ i * B1) atTop
        (nhds (∑' k, c ^ k * B1)) := by
      simpa [hgeo.tsum_eq] using hgeo.tendsto_sum_nat
    have hsumle :
        (∑' k, ‖c ^ k * (r (t + k) ω + γ * M.V θ γ (t + k + 1) (s (t + k + 1) ω) -
          M.V θ γ (t + k) (s (t + k) ω))‖) ≤ ∑' k, c ^ k * B1 :=
      le_of_tendsto_of_tendsto hs.hasSum.tendsto_sum_nat htendB
        (Filter.Eventually.of_forall fun N =>
          Finset.sum_le_sum fun k _ => hpt k)
    exact hsumle.trans (hgeo.tsum_eq).le
  -- `c`-discounted advantage against the density score collapses to the first residual
  have hinner : ∀ c ∈ Set.Ico (0 : ℝ) 1, ∀ t, ∫ ω,
    (∑' k, c ^ k * (r (t + k) ω + γ * M.V θ γ (t + k + 1) (s (t + k + 1) ω) -
      M.V θ γ (t + k) (s (t + k) ω))) •
      fderiv ℝ (fun θ' => Real.log (M.π θ' (s t ω) (a t ω))) θ ∂(M θ) =
    ∫ ω, (r t ω + γ * M.V θ γ (t + 1) (s (t + 1) ω) - M.V θ γ t (s t ω)) •
      fderiv ℝ (fun θ' => Real.log (M.π θ' (s t ω) (a t ω))) θ ∂(M θ) :=
    fun c hc' t =>
      Integral_SMul.of.In_Ico.In_Ico.All_EqWithDensity
        (M := M) h₀ hfactor.htr.stage_eq hπ θ hVm hc' t ψ hψ ⟨Ms, hMs'⟩ hR
  have hMssup : sup[y, u] ‖fderiv ℝ (fun θ' => Real.log (M.π θ' y u)) θ‖ < ∞ :=
    ⟨Ms, by
      rintro y hy
      obtain ⟨p, hp⟩ := hy
      rw [← hp]
      exact hMs' p.1 p.2⟩
  have hbase :
    ∇[θ] 𝔼[r: M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ r) =
      𝔼[r, s, a : M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ fun t ↦
        (((γ ^ (id : ℕ → ℕ)) ⬝ᵥ (r[t:] + γ • V_δ[t + 1] s[t + 1:] - V_δ[t] s[t:])) •
          ∇[θ] Real.log (M.π θ (s t) (a t)))) :=
    GradExpectDotPow_Id.eq.ExpectDotFunSMul_GradLogProbCond.of.GtInftySup.All_Differentiable_Prob.All_Integrable.All_LeNormGrad.All_Eq_Joint.All_EqWithDensity.In_Ico
      (M := M) h₀ hfactor.htr.stage_eq hπ hVm h₂π h₃π hBddπ hIntgπ hφ' hMssup hR
  -- rewrite V_δ sugar into pointwise residual form for dual conversion
  have hbaseexp :
    ∇[θ] 𝔼[r: M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ r) =
      𝔼[r, s, a : M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ fun t ↦
        (((γ ^ (id : ℕ → ℕ)) ⬝ᵥ
            (fun k => r (t + k) + γ * M.V θ γ (t + k + 1) (s (t + k + 1)) - M.V θ γ (t + k) (s (t + k)))) •
          ∇[θ] Real.log (M.π θ (s t) (a t)))) := by
    refine hbase.trans ?_
    refine congrArg
      (Expectation.ofRV (M θ)
        (Expectation.asRV r, Expectation.asRV s, Expectation.asRV a)) ?_
    funext integ
    simp only [Dot.dot, Function.hPow_apply, id_eq]
    refine tsum_congr fun t => ?_
    congr 1
    congr 1
    refine tsum_congr fun k => ?_
    have hk : t + 1 + k = t + k + 1 := by omega
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, V_δ,
      Function.getSliceFrom_apply, GetElem.nat_apply, hk]
  -- Dot sugar ↔ path tsum sugar
  have hDotγ :
    𝔼[r, s, a : M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ fun t ↦
        (((γ ^ (id : ℕ → ℕ)) ⬝ᵥ
            (fun k => r (t + k) + γ * M.V θ γ (t + k + 1) (s (t + k + 1)) - M.V θ γ (t + k) (s (t + k)))) •
          ∇[θ] Real.log (M.π θ (s t) (a t)))) =
      𝔼[r, s, a : M θ](
        ∑' t, γ ^ t •
          (((fun k : ℕ => γ ^ k) ⬝ᵥ
              (fun k => r (t + k) + γ * M.V θ γ (t + k + 1) (s (t + k + 1)) - M.V θ γ (t + k) (s (t + k)))) •
            ∇[θ] Real.log (M.π θ (s t) (a t)))) := by
    refine congrArg
      (Expectation.ofRV (M θ)
        (Expectation.asRV r, Expectation.asRV s, Expectation.asRV a)) ?_
    funext integ
    simp only [Dot.dot, Function.hPow_apply, id_eq]
  have hDotc :
    𝔼[r, s, a : M θ](
        ∑' t, γ ^ t •
          (((fun k : ℕ => (γ * ℓ) ^ k) ⬝ᵥ
              (fun k => r (t + k) + γ * M.V θ γ (t + k + 1) (s (t + k + 1)) - M.V θ γ (t + k) (s (t + k)))) •
            ∇[θ] Real.log (M.π θ (s t) (a t)))) =
      𝔼[r, s, a : M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ fun t ↦
        ((((γ * ℓ) ^ (id : ℕ → ℕ)) ⬝ᵥ
            (fun k => r (t + k) + γ * M.V θ γ (t + k + 1) (s (t + k + 1)) - M.V θ γ (t + k) (s (t + k)))) •
          ∇[θ] Real.log (M.π θ (s t) (a t)))) := by
    refine congrArg
      (Expectation.ofRV (M θ)
        (Expectation.asRV r, Expectation.asRV s, Expectation.asRV a)) ?_
    funext integ
    simp only [Dot.dot, Function.hPow_apply, id_eq]
  set Bγ : ℝ := (1 - γ)⁻¹ * B1
  set Bc : ℝ := (1 - γ * ℓ)⁻¹ * B1
  have hA₁ :=
    Eq_SymmToDualTSum_SMulPow_Integral_SMulTSum_MulPow_FderivLogToRealProbCond.of.GtInftySup.All_Differentiable.AeAll_LeNormTSum_MulPow.All_Measurable.All_Eq_Joint.All_EqWithDensity1
      (M := M) (θ := θ) (γ := γ) (c := γ)
      (X := fun s _ r k => r k + γ * M.V θ γ (k + 1) (s (k + 1)) - M.V θ γ k (s k))
      (B := Bγ) (Ms := Ms) h₀ hfactor.htr.stage_eq hmeas (hbd γ h₀) hφ hMspol
  have hA₂ :=
    Eq_SymmToDualTSum_SMulPow_Integral_SMulTSum_MulPow_FderivLogToRealProbCond.of.GtInftySup.All_Differentiable.AeAll_LeNormTSum_MulPow.All_Measurable.All_Eq_Joint.All_EqWithDensity1
      (M := M) (θ := θ) (γ := γ) (c := γ * ℓ)
      (X := fun s _ r k => r k + γ * M.V θ γ (k + 1) (s (k + 1)) - M.V θ γ k (s k))
      (B := Bc) (Ms := Ms) h₀ hfactor.htr.stage_eq hmeas (hbd (γ * ℓ) hc) hφ hMspol
  have hsplit :
    ∇[θ] 𝔼[r: M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ r) =
      𝔼[r, s, a : M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ fun t ↦
        ((((γ * ℓ) ^ (id : ℕ → ℕ)) ⬝ᵥ
            (fun k => r (t + k) + γ * M.V θ γ (t + k + 1) (s (t + k + 1)) - M.V θ γ (t + k) (s (t + k)))) •
          ∇[θ] Real.log (M.π θ (s t) (a t)))) :=
    hbaseexp.trans (hDotγ.trans (hA₁.symm.trans
      ((congrArg (InnerProductSpace.toDual ℝ Θ).symm
          (tsum_congr fun t => by rw [hinner γ h₀ t, hinner (γ * ℓ) hc t])).trans
        (hA₂.trans hDotc))))
  have hPol :
    ∇[θ] 𝔼[r: M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ r) =
      𝔼[r, s, a : M θ]((γ ^ (id : ℕ → ℕ)) ⬝ᵥ fun t ↦
        ((((γ * ℓ) ^ (id : ℕ → ℕ)) ⬝ᵥ (r[t:] + γ • V_δ[t + 1] s[t + 1:] - V_δ[t] s[t:])) •
          ∇[θ] Real.log (M.π θ (s t) (a t)))) := by
    refine hsplit.trans ?_
    refine congrArg
      (Expectation.ofRV (M θ)
        (Expectation.asRV r, Expectation.asRV s, Expectation.asRV a)) ?_
    funext integ
    simp only [Dot.dot, Function.hPow_apply, id_eq]
    refine tsum_congr fun t => ?_
    congr 1
    congr 1
    refine tsum_congr fun k => ?_
    have hk : t + k + 1 = t + 1 + k := by omega
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, V_δ,
      Function.getSliceFrom_apply, GetElem.nat_apply, hk]
  refine hPol.trans ?_
  refine congrArg
    (Expectation.ofRV (M θ)
      (Expectation.asRV r, Expectation.asRV s, Expectation.asRV a)) ?_
  funext integ
  simp only [Dot.dot, Function.hPow_apply, id_eq]
  refine tsum_congr fun t => ?_
  have hsc :=
    congrArg (fun φ : Θ → ℝ => gradient φ θ)
      (funext fun θ' => by
        have : SinglePSpace (M θ') (fun ω => (a t ω, s t ω)) := hInst θ' t
        exact congrArg Real.log (hfactor.factor θ' t (integ.2.1 t) (integ.2.2 t)))
  rw [hsc]
  congr 1


-- created on 2026-10-20
-- updated on 2026-11-23
