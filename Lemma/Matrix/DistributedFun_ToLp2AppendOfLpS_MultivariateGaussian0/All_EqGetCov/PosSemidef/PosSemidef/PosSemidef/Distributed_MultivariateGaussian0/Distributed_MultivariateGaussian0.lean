import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Notation.Probability.HasLaw
import Syntax.LinearAlgebra.Matrix.Pow
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Initialize.Tactic.Attr.Basic
open Finset Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace


/--
If `x` and `y` are zero-mean multivariate Gaussian, their concatenation is
jointly Gaussian, and the cross-covariance is `S_xy`, then the concatenated
vector is multivariate Gaussian with the block covariance of `S_x`, `S_xy`,
and `S_y`.
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {n m : ℕ}
  {x : Ω → EuclideanSpace ℝ (Fin n)}
  {y : Ω → EuclideanSpace ℝ (Fin m)}
  {S_x : ℝ ^ [n, n]}
  {S_y : ℝ ^ [m, m]}
  {S_xy : ℝ ^ [n, m]}
  {S : ℝ ^ [(n + m), (n + m)]}
-- given
  (h₀ : x ∼[π] multivariateGaussian 0 S_x)
  (h₁ : y ∼[π] multivariateGaussian 0 S_y)
  (h₂ : S_x.PosSemidef)
  (h₃ : S_y.PosSemidef)
  (h₄ : S.PosSemidef)
  (h₅ : HasGaussianLaw
      (fun ω ↦ (WithLp.toLp 2 ((x ω).ofLp ++ (y ω).ofLp) :
        EuclideanSpace ℝ (Fin (n + m)))) π)
  (h₆ : ∀ i j, cov[fun ω ↦ x ω i, fun ω ↦ y ω j; π] = S_xy i j)
  (h₇ : S = (Matrix.fromBlocks S_x S_xy S_xyᵀ S_y).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm) :
-- imply
  (fun ω ↦ (WithLp.toLp 2 ((x ω).ofLp ++ (y ω).ofLp) :
      EuclideanSpace ℝ (Fin (n + m)))) ∼[π]
    multivariateGaussian 0 S := by
-- proof
  let z : Ω → EuclideanSpace ℝ (Fin (n + m)) :=
    fun ω ↦ WithLp.toLp 2 ((x ω).ofLp ++ (y ω).ofLp)
  have hzx (i : Fin n) : (fun ω ↦ z ω (Fin.castAdd m i)) = fun ω ↦ x ω i := by
    funext ω
    simp [z, HAppend.hAppend, Fin.append_left]
  have hzy (j : Fin m) : (fun ω ↦ z ω (Fin.natAdd n j)) = fun ω ↦ y ω j := by
    funext ω
    simp [z, HAppend.hAppend, Fin.append_right]
  have hcoord (k : Fin (n + m)) : MemLp (fun ω ↦ z ω k) 2 π := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    ·
      rw [hzx]
      exact h₀.memLp_fun_comp (f := fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
        ((IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S_x)).eval_piLp i)
    ·
      rw [hzy]
      exact h₁.memLp_fun_comp (f := fun z : EuclideanSpace ℝ (Fin m) ↦ z j)
        ((IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S_y)).eval_piLp j)
  have hcov_xx (i i' : Fin n) :
    cov[fun ω ↦ x ω i, fun ω ↦ x ω i'; π] = S_x i i' := by
    rw [h₀.covariance_fun_comp
      (f := fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
      (g := fun z : EuclideanSpace ℝ (Fin n) ↦ z i')
      (by fun_prop) (by fun_prop),
      covariance_eval_multivariateGaussian h₂]
  have hcov_yy (j j' : Fin m) :
    cov[fun ω ↦ y ω j, fun ω ↦ y ω j'; π] = S_y j j' := by
    rw [h₁.covariance_fun_comp
      (f := fun z : EuclideanSpace ℝ (Fin m) ↦ z j)
      (g := fun z : EuclideanSpace ℝ (Fin m) ↦ z j')
      (by fun_prop) (by fun_prop),
      covariance_eval_multivariateGaussian h₃]
  have hcov_yx (j : Fin m) (i : Fin n) :
    cov[fun ω ↦ y ω j, fun ω ↦ x ω i; π] = S_xyᵀ j i := by
    rw [covariance_comm, h₆]
    simp
  have hS_apply (k l : Fin (n + m)) :
    cov[fun ω ↦ z ω k, fun ω ↦ z ω l; π] = S k l := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    ·
      refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) l
      ·
        simp [hzx, hcov_xx, h₇, fromBlocks_apply₁₁]
      ·
        simp [hzx, hzy, h₆, h₇, fromBlocks_apply₁₂]
    ·
      refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) l
      ·
        simp [hzy, hzx, hcov_yx, h₇, fromBlocks_apply₂₁]
      ·
        simp [hzy, hcov_yy, h₇, fromBlocks_apply₂₂]
  have hmean_x : π[x] = 0 := by
    rw [h₀.integral_eq, integral_id_multivariateGaussian]
  have hmean_y : π[y] = 0 := by
    rw [h₁.integral_eq, integral_id_multivariateGaussian]
  have hmean_z : π[z] = 0 := by
    ext k
    have hz_int : ∀ k, Integrable (fun ω ↦ z ω k) π :=
      fun k ↦ (hcoord k).integrable (by norm_num)
    rw [eval_integral_piLp hz_int]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    ·
      have hx_int : ∀ i, Integrable (fun ω ↦ x ω i) π :=
        fun i ↦ (h₀.memLp_fun_comp (f := fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
          ((IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S_x)).eval_piLp i)).integrable
          (by norm_num)
      simp [hzx, ← eval_integral_piLp hx_int, hmean_x]
    ·
      have hy_int : ∀ j, Integrable (fun ω ↦ y ω j) π :=
        fun j ↦ (h₁.memLp_fun_comp (f := fun z : EuclideanSpace ℝ (Fin m) ↦ z j)
          ((IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S_y)).eval_piLp j)).integrable
          (by norm_num)
      simp [hzy, ← eval_integral_piLp hy_int, hmean_y]
  refine ⟨h₅.aemeasurable, ?_⟩
  have := h₅.isGaussian_map
  apply IsGaussian.ext
  ·
    rw [integral_map (μ := π) (φ := z) (f := id) h₅.aemeasurable (by fun_prop)]
    simp only [id_eq]
    apply Eq.trans hmean_z
    exact integral_id_multivariateGaussian.symm
  ·
    ext u v
    have hmap :
      π.map z = π.map (fun ω ↦ WithLp.toLp 2 (fun k ↦ z ω k)) :=
      rfl
    rw [hmap, covarianceBilin_apply_pi hcoord]
    have hid : (fun w : EuclideanSpace ℝ (Fin (n + m)) ↦ w) =
        fun w ↦ WithLp.toLp 2 (fun k ↦ w k) := by
      funext w
      ext k
      simp
    rw [show multivariateGaussian (0 : EuclideanSpace ℝ (Fin (n + m))) S =
        (multivariateGaussian 0 S).map id from Measure.map_id.symm]
    rw [show (id : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))) =
        fun w ↦ WithLp.toLp 2 (fun k ↦ w k) from hid]
    rw [covarianceBilin_apply_pi (μ := multivariateGaussian 0 S)
      (X := fun k w ↦ w k)]
    ·
      refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
      rw [hS_apply, covariance_eval_multivariateGaussian h₄]
    ·
      intro k
      exact (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S)).eval_piLp k


-- created on 2023-04-30
-- updated on 2026-12-23
