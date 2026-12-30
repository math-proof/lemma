import Syntax.Term.Pow_Prod
import Def.Data.Vector.Functions
import Instance.Analysis.InnerProductSpace.EuclideanVec
import Instance.Data.Pi.Sub
import Instance.LinearAlgebra.Matrix.EuclideanVec
import Lemma.Real.Grad.eq.Stack
import Instance.Analysis.SpecialFunctions.Exponential
import Def.GradSugar.TermElabMExpr.Term.Term.Ident
import Def.Delab
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Def.Function.Function
open Real
open scoped Matrix


/--
The Jacobian of softmax with respect to the input vector `x`. The gradient of
output component `j` is its softmax weight times the difference between the
gradient of logit `j` and the softmax-weighted sum of the logit gradients.
-/
@[path]
private lemma main
  {n : ℕ}
  {F : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)}
  {x : EuclideanSpace ℝ (Fin n)}
-- given
  (h₀ : DifferentiableAt ℝ F x) :
-- imply
  ∇[x] (F x).softmax =
    (F x).softmax •
      (∇[x] F x - (F x).softmax ᵥ* (∇[x] F x : ℝ ^ (n × n))) := by
-- proof
  have hM : (∇[x] F x : ℝ ^ (n × n)) =
    Matrix.of (fun i : Fin n => WithLp.ofLp (∇[x] F x i)) := rfl
  rw [hM]
  have h := differentiableAt_pi.mp h₀
  funext j
  ext k
  have hR :
    ((F x).softmax •
        (∇[x] F x - (F x).softmax ᵥ* Matrix.of (fun i : Fin n => WithLp.ofLp (∇[x] F x i)))) j =
      (F x).softmax j •
        (∇[x] F x j - WithLp.toLp 2 ((F x).softmax ᵥ* Matrix.of (fun i : Fin n => WithLp.ofLp (∇[x] F x i)))) :=
    rfl
  rw [hR]
  let S := fun y : EuclideanSpace ℝ (Fin n) => ∑ i : Fin n, (F y i).exp
  have hsoft (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (F y).softmax i = (F y i).exp / S y := by
    rw [Function.softmax, Function.sum, finsum_eq_sum_of_fintype]
    rfl
  simp only [hsoft, PiLp.smul_apply, PiLp.sub_apply,
    Matrix.vecMul_apply_eq_sum, Matrix.of_apply, smul_eq_mul, Grad.eq.Stack]
  have hS : 0 < S x := Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  have hden : HasFDerivAt S
    (∑ i : Fin n, (F x i).exp • fderiv ℝ (fun y => F y i) x) x :=
    HasFDerivAt.fun_sum fun i _ => (h i).hasFDerivAt.exp
  have hq := (h j).hasFDerivAt.exp.fun_mul
    ((hasDerivAt_inv hS.ne').comp_hasFDerivAt x hden)
  conv_lhs => simp only [div_eq_mul_inv]
  simp only [Function.comp_apply] at hq
  rw [hq.fderiv]
  simp only [add_apply, smul_apply,
    sum_apply, smul_eq_mul]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  field_simp [hS.ne']
  ring


-- created on 2023-03-18
-- updated on 2026-12-29
