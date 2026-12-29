import Def.Matrix.Matrix
import Mathlib.LinearAlgebra.Matrix.Defs
import Class.Analysis.SpecialFunctions.Exponential
import Instance.Analysis.SpecialFunctions.Logarithm
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Syntax.LinearAlgebra.Matrix.Ones
import Syntax.Term.Pow_Prod
import Instance.Data.Nat.Nat
import Instance.LinearAlgebra.Matrix.IsClose
import Theorem.Matrix.Eq_Mul.Type.Type.Type
import Lemma.Hyperreal.InfiniteNeg.is.Infinite.Lt_0
import Lemma.Hyperreal.GtInfty0
open Matrix Hyperreal
open scoped Matrix


/-- For a Boolean mask, masked softmax has an exact log-domain representation.
Writing `δ = exp(-∞)` and `«ε» = δ / (1 - δ)`, the factor `Ξ + «ε»` differs from
`exp((Ξ - 1)∞)` only by the positive row-independent scalar `(1 - δ)⁻¹`, which
cancels in softmax. -/
@[path]
private lemma main
  {n m : ℕ}
-- given
  (Ξ : Bool ^ (n × m))
  (A : ℝ ^ (n × m)) :
-- imply
  let «ε» : ℝ* := Exp.exp (-∞) / (1 - Exp.exp (-∞))
  ((A : ℝ* ^ (n × m)) + ((Ξ : ℝ* ^ (n × m)) - (𝟙[n, m] : ℝ* ^ (n × m))) * ∞).softmax =
    ((A : ℝ* ^ (n × m)).exp ⊙
      ((Ξ : ℝ* ^ (n × m)) + «ε» • (𝟙[n, m] : ℝ* ^ (n × m)))).log.softmax := by
-- proof
  intro «ε»
  let δ : ℝ* := Exp.exp (-∞)
  let E : ℝ* ^ (n × m) :=
    (A : ℝ* ^ (n × m)).exp ⊙ ((Ξ : ℝ* ^ (n × m)) + «ε» • (𝟙[n, m] : ℝ* ^ (n × m)))
  have hδpos : 0 < δ := ExpPos.exp_pos _
  have hδlt : δ < 1 := by
    have h : (-∞ : ℝ*) < 0 := ((InfiniteNeg.is.Infinite.Lt_0 (-∞)).mp (by simpa using GtInfty0)).2
    simpa [δ, Exp.exp_zero] using ExpPos.exp_lt_exp.mpr h
  have h1 : 1 - δ ≠ 0 := by linarith
  have hepos : 0 < «ε» := div_pos hδpos (by linarith)
  have he : «ε» = δ * (1 - δ)⁻¹ := by
    dsimp [«ε», δ]
    rw [div_eq_mul_inv]
  have h1e : 1 + «ε» = (1 - δ)⁻¹ := by
    rw [he]
    field_simp
    ring
  let y : ℝ* ^ (n × m) :=
    (A : ℝ* ^ (n × m)) + ((Ξ : ℝ* ^ (n × m)) - (𝟙[n, m] : ℝ* ^ (n × m))) * ∞
  let c : ℝ* := (1 - δ)⁻¹
  have hE (i : Fin n) (j : Fin m) : E i j = c * Exp.exp (y i j) := by
    cases hb : Ξ i j
    ·
      simp [E, y, hb, c, Matrix.exp, Matrix.hadamard_apply, Matrix.add_apply,
        Matrix.mul_scalar_apply, Matrix.of_apply, Pi.sub_apply, smul_eq_mul]
      rw [he, sub_eq_add_neg, Exp.exp_add]
      rw [show δ = Exp.exp (-∞) from rfl]
      ring
    ·
      simp [E, y, hb, c, Matrix.exp, Matrix.hadamard_apply, Matrix.add_apply,
        Matrix.mul_scalar_apply, Matrix.of_apply, Pi.sub_apply, smul_eq_mul]
      rw [h1e]
      ring
  have hEpos (i : Fin n) (j : Fin m) : 0 < E i j := by
    rw [hE]
    exact mul_pos (inv_pos.mpr (by linarith)) (ExpPos.exp_pos _)
  have hexp (i : Fin n) (j : Fin m) : Exp.exp (Log.log (E i j)) = E i j := by
    have h := LogPos.exp_log_eq_abs (hEpos i j).ne'
    change Exp.exp (Log.log (E i j)) = |E i j| at h
    simpa [abs_of_pos (hEpos i j)] using h
  ext i j
  simp only [Matrix.softmax, Matrix.of_apply, Function.softmax]
  change Exp.exp (y i j) / (Exp.exp (y i)).sum =
    Exp.exp (Log.log (E i j)) / (fun j => Exp.exp (Log.log (E i j))).sum
  rw [show (fun j => Exp.exp (Log.log (E i j))) = (fun j => E i j) from funext (hexp i)]
  have hsum : (fun j => E i j).sum = c * (fun j => Exp.exp (y i j)).sum := by
    rw [Function.sum, Function.sum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact hE i j
  rw [hexp i j, hE i j, hsum]
  exact (mul_div_mul_left _ _ (inv_ne_zero h1)).symm


-- created on 2026-12-23
