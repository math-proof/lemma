import Def.Matrix_Fin.Matrix_Fin.Int
import Lemma.Matrix.Lt0Sum_DotProductCircS
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Matrix.Basic
import Class.Data.Set.Add
import Class.Data.Nat.GCD.Intfunc
import Abbrev.Probability.Process.StochasticProcessTypes.Part2
import Class.RowStochastic.Type.Fintype.Matrix
import Class.StochasticIrreducible.Type.Fintype.DecidableEq.Matrix.RowStochastic
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Theorem.Matrix.EqGet.Type
import Def.Matrix.Function
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.Transpose.Matrix.Matrix
import Instance.Transpose.FunctionFin_Function.FunctionFin_Function
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Notation.Transpose
open Matrix Finset Real
open scoped Matrix Transpose


/--
For shifted ELU features and a nonempty feature dimension, the causal weights
in equations (16)–(18) of [Linear Attention, part 1](http://myhz0606.com/article/linear_attention_p1)
form a probability distribution on each inclusive prefix. Every allowed token
has positive weight. Normalization here uses no additive regularizer.
-/
@[path]
private lemma main
  [NeZero (r : ℕ)]
  {n : ℕ}
-- given
  (Q K : ℝ ^ (n × r)) :
-- imply
  let φ := fun x : ℝ => x.elu + 1
  let A := (Q.map φ * (K.map φ)ᵀ).tril
  let B := A / (A.sum₁ : Fin 1 → Fin n → ℝ)ᵀ
  RowStochastic B ∧ ∀ i j : Fin n, B[i][j] > 0 ↔ j ≤ i := by
-- proof
  intro φ A B
  have hp (i j : Fin n) : 0 < (Q.map φ * (K.map φ)ᵀ)[i][j] :=
    sum_pos (fun (a : Fin r) _ => mul_pos (GtAddElu_10 (x := Q[i][a])) (GtAddElu_10 (x := K[j][a]))) univ_nonempty
  have entry (i j : Fin n) : A i j = if j ≤ i then (Q.map φ * (K.map φ)ᵀ) i j else 0 := by
    simp only [A, Matrix.tril, Matrix.masked_fill, Matrix.of_apply, decide_eq_true_eq,
      show (j : ℤ) - (i : ℤ) > 0 ↔ ¬ j ≤ i by omega, ite_not]
  have hd (i : Fin n) : 0 < A[i].sum := by
    rw [Function.sum, finsum_eq_sum_of_fintype]
    have h : univ.filter (fun k => k ≤ i) = Finset.Iic i := by ext; simp
    simp only [getElem_apply, entry, ← sum_filter, h]
    exact Lt0Sum_DotProductCircS i Q[i] K
  constructor
  ·
    constructor
    intro i
    constructor
    ·
      intro j
      apply div_nonneg _ (hd i).le
      change 0 ≤ A i j
      rw [entry]
      exact ite_nonneg (hp i j).le le_rfl
    ·
      change (∑ j : Fin n, A[i][j] / A[i].sum) = 1
      rw [← Finset.sum_div]
      simpa only [Function.sum, finsum_eq_sum_of_fintype, GetElem.fin] using div_self (hd i).ne'
  ·
    intro i j
    change 0 < A[i][j] / A[i].sum ↔ _
    rw [lt_div_iff₀ (hd i), zero_mul]
    change 0 < A i j ↔ _
    rw [entry]
    split
    · exact iff_of_true (hp i j) ‹j ≤ i›
    · simp [‹¬ j ≤ i›]


-- created on 2026-12-25
-- updated on 2026-12-27
