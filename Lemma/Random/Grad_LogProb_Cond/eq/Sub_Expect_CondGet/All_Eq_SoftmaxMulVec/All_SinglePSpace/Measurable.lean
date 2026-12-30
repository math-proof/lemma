import Lemma.Random.MeasurableJoint.is.Measurable.Measurable
import Lemma.Random.Prob_Cond.eq.Div.SinglePSpacePi
import Lemma.Real.Grad_Add_Dot.simp
import Theorem.Probability.CondExpectation
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Def.GradSugar.TermElabMExpr.Term.Term.Ident
import Def.Delab
import Def.Function.Function
import Instance.Analysis.InnerProductSpace.EuclideanVec
import Instance.Analysis.Real.Numbers
import Instance.Analysis.SpecialFunctions.Exponential
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open MeasureTheory ProbabilityTheory Random Matrix InnerProductSpace
open scoped ENNReal.ToRealCoe Matrix


/--
Softmax policy: if the conditional action probabilities are the softmax of the linear
scores `φ(s) *ᵥ θ`, then the score is the observed feature minus its conditional
expectation under the same policy.
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  [CountableMeasure (Fin m)]
  [@MeasurableSingletonClass (Fin m) ReferenceMeasure.toMeasurableSpace]
  [StandardBorelSpace (Fin m)] [Nonempty (Fin m)]
  [CountableMeasure S] [Countable S] [MeasurableSingletonClass S]
  {a : Ω → Fin m} {s : Ω → S}
  {π : EuclideanSpace ℝ (Fin n) → Measure Ω}
  {φ : S → ℝ ^ (m × n)}
  {θ : EuclideanSpace ℝ (Fin n)}
-- given
  (h_as : Measurable (a, s))
  (h_P : ∀ θ, SinglePSpace (π θ) (a, s))
  (h : ∀ θ («\sf{s}» : S),
    ([«\sf{a}» < m] (ℙ[π θ](a = «\sf{a}» | s = «\sf{s}») : ℝ)) =
      (φ «\sf{s}» *ᵥ θ).softmax)
  («\sf{s}» : S)
  («\sf{a}» : Fin m) :
-- imply
  have := h_P
  ∇[θ] (ℙ[π θ](a = «\sf{a}» | s = «\sf{s}») : ℝ).log =
    (φ «\sf{s}»)[«\sf{a}»] - 𝔼[a: π θ]((φ «\sf{s}»)[a] | s = «\sf{s}») := by
-- proof
  have h_a : Measurable a := (Measurable.Measurable.of.MeasurableJoint h_as).1
  have h_s : Measurable s := (Measurable.Measurable.of.MeasurableJoint h_as).2
  let logits (θ' : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ := φ «\sf{s}» *ᵥ θ'
  have hP (θ' : EuclideanSpace ℝ (Fin n)) (b : Fin m) :
    (ℙ[π θ'](a = b | s = «\sf{s}») : ℝ) = (logits θ').softmax b :=
    congrFun (h θ' «\sf{s}») b
  have hsumexp_pos (θ' : EuclideanSpace ℝ (Fin n)) :
    0 < ∑ i : Fin m, Real.exp (logits θ' i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨«\sf{a}», Finset.mem_univ _⟩
  have hsoft_eq (θ' : EuclideanSpace ℝ (Fin n)) (b : Fin m) :
    (logits θ').softmax b =
      Real.exp (logits θ' b) / ∑ i : Fin m, Real.exp (logits θ' i) := by
    simp [Function.softmax, Exp.exp, Function.sum, finsum_eq_sum_of_fintype]
    rfl
  have hsoft_pos (θ' : EuclideanSpace ℝ (Fin n)) (b : Fin m) :
    0 < (logits θ').softmax b := by
    rw [hsoft_eq]
    exact div_pos (Real.exp_pos _) (hsumexp_pos θ')
  have hlog :
    (fun θ' : EuclideanSpace ℝ (Fin n) =>
      Real.log (ℙ[π θ'](a = «\sf{a}» | s = «\sf{s}») : ℝ)) =
      fun θ' =>
        logits θ' «\sf{a}» - Real.log (∑ i : Fin m, Real.exp (logits θ' i)) := by
    funext θ'
    rw [hP, hsoft_eq, Real.log_div (Real.exp_ne_zero _) (hsumexp_pos θ').ne', Real.log_exp]
  have hdot (b : Fin m) :
    (fun θ' : EuclideanSpace ℝ (Fin n) => logits θ' b) =
      fun θ' => ⟪(φ «\sf{s}» b : EuclideanSpace ℝ (Fin n)), θ'⟫_ℝ := by
    funext θ'
    simp [logits, Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
  have hgrad_dot (b : Fin m) :
    gradient (fun θ' : EuclideanSpace ℝ (Fin n) => logits θ' b) θ =
      (φ «\sf{s}» b : EuclideanSpace ℝ (Fin n)) := by
    rw [hdot]
    simpa using Real.Grad_Add_Dot.simp (n := n)
      (b := (φ «\sf{s}» b : EuclideanSpace ℝ (Fin n))) (x := θ) (c := 0)
  have hdiff_dot (b : Fin m) :
    Differentiable ℝ (fun θ' : EuclideanSpace ℝ (Fin n) => logits θ' b) := by
    rw [hdot]
    exact (innerSL ℝ (φ «\sf{s}» b : EuclideanSpace ℝ (Fin n))).differentiable
  have hdiff_sumexp :
    Differentiable ℝ
      (fun θ' : EuclideanSpace ℝ (Fin n) => ∑ i : Fin m, Real.exp (logits θ' i)) :=
    Differentiable.fun_sum fun i _ => (hdiff_dot i).exp
  have hdiff_logsum :
    DifferentiableAt ℝ
      (fun θ' : EuclideanSpace ℝ (Fin n) =>
        Real.log (∑ i : Fin m, Real.exp (logits θ' i))) θ :=
    hdiff_sumexp.differentiableAt.log (hsumexp_pos θ).ne'
  have hgrad_log :
    gradient
      (fun θ' : EuclideanSpace ℝ (Fin n) =>
        Real.log (ℙ[π θ'](a = «\sf{a}» | s = «\sf{s}») : ℝ)) θ =
      gradient (fun θ' => logits θ' «\sf{a}») θ - gradient (fun θ' => Real.log (∑ i : Fin m, Real.exp (logits θ' i))) θ := by
    rw [hlog]
    unfold gradient
    rw [fderiv_fun_sub (hdiff_dot «\sf{a}»).differentiableAt hdiff_logsum, map_sub]
  have hgrad_sumexp :
    gradient
      (fun θ' : EuclideanSpace ℝ (Fin n) => ∑ i : Fin m, Real.exp (logits θ' i)) θ =
      ∑ i : Fin m, Real.exp (logits θ i) •
        (φ «\sf{s}» i : EuclideanSpace ℝ (Fin n)) := by
    unfold gradient
    rw [fderiv_fun_sum fun i _ => (hdiff_dot i).exp.differentiableAt, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hdiff_dot i).differentiableAt.hasFDerivAt.exp.fderiv, map_smul]
    change Real.exp (logits θ i) • gradient (fun θ' => logits θ' i) θ = _
    rw [hgrad_dot]
  have hgrad_logsum :
    gradient
      (fun θ' : EuclideanSpace ℝ (Fin n) =>
        Real.log (∑ i : Fin m, Real.exp (logits θ' i))) θ =
      ∑ i : Fin m, (logits θ).softmax i •
        (φ «\sf{s}» i : EuclideanSpace ℝ (Fin n)) := by
    have hS := hdiff_sumexp.differentiableAt (x := θ)
    unfold gradient
    rw [(hS.hasFDerivAt.log (hsumexp_pos θ).ne').fderiv, map_smul, ← gradient, hgrad_sumexp]
    simp_rw [hsoft_eq, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [(hsumexp_pos θ).ne']
  have hE :
    𝔼[a: π θ](φ «\sf{s}» a | s = «\sf{s}») =
      ∑ i : Fin m, (logits θ).softmax i • φ «\sf{s}» i := by
    have hprob : 0 < (ℙ[π θ](a = «\sf{a}» | s = «\sf{s}») : ℝ) := by
      rw [hP]
      exact hsoft_pos θ «\sf{a}»
    have hpos : (π θ).map s {«\sf{s}»} ≠ 0 := by
      intro h0
      have hdiv :=
        Prob_Cond.eq.Div.SinglePSpacePi (π := π θ) (x := a) (y := s)
          inferInstance «\sf{a}» «\sf{s}»
      have hmarg : (π θ) (s ⁻¹' {«\sf{s}»}) = 0 := by
        rwa [Measure.map_apply h_s (measurableSet_singleton «\sf{s}»)] at h0
      have hzero : (ℙ[π θ](a = «\sf{a}» | s = «\sf{s}») : ℝ) = 0 := by
        rw [show (ℙ[π θ](a = «\sf{a}» | s = «\sf{s}») : ℝ) =
          (ℙ[π θ](a = «\sf{a}» | s = «\sf{s}») : ℝ₊).toReal from rfl]
        rw [hdiv, hmarg]
        if hj : (π θ) (a ⁻¹' {«\sf{a}»} ∩ s ⁻¹' {«\sf{s}»}) = 0 then
          simp [hj]
        else
          simp [ENNReal.div_zero hj]
      linarith
    have hMass (i : Fin m) :
      Measure.real ((π θ)[|s ⁻¹' {«\sf{s}»}].map a) {i} =
        (ℙ[π θ](a = i | s = «\sf{s}») : ℝ) := by
      rw [measureReal_def, Measure.map_apply h_a (measurableSet_singleton i),
        cond_apply (h_s (measurableSet_singleton «\sf{s}»)), Set.inter_comm,
        ← ENNReal.div_eq_inv_mul,
        Prob_Cond.eq.Div.SinglePSpacePi (π := π θ) (x := a) (y := s)
          inferInstance i «\sf{s}»]
    simp only [Expectation.asRV_function]
    rw [Expectation.condEval_eq_condEvent h_a h_s hpos, Expectation.condEvent,
      expectation_bochner]
    change
      ∫ b : Fin m, φ «\sf{s}» b ∂(π θ)[|s ⁻¹' {«\sf{s}»}].map a =
        ∑ i : Fin m, (logits θ).softmax i • φ «\sf{s}» i
    refine (integral_fintype Integrable.of_finite).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hMass, hP]
  have hE' :
    (𝔼[a: π θ](φ «\sf{s}» a | s = «\sf{s}») : EuclideanSpace ℝ (Fin n)) =
      ∑ i : Fin m, (logits θ).softmax i •
        (φ «\sf{s}» i : EuclideanSpace ℝ (Fin n)) := by
    rw [hE]
    simp
  change
    gradient
      (fun θ' : EuclideanSpace ℝ (Fin n) =>
        Real.log (ℙ[π θ'](a = «\sf{a}» | s = «\sf{s}») : ℝ)) θ =
      (φ «\sf{s}» «\sf{a}» : EuclideanSpace ℝ (Fin n)) - 𝔼[a: π θ](φ «\sf{s}» a | s = «\sf{s}»)
  rw [hgrad_log, hgrad_dot, hgrad_logsum, hE']


-- created on 2023-03-18
-- updated on 2026-12-24
