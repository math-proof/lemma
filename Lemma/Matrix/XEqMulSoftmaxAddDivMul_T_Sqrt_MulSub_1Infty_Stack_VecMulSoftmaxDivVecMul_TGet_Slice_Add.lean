import Lemma.Matrix.XEqMulSoftmaxAdd_Mul_Infty_Stack_DivVecMulGetS_Slice_Add_1Sum
open Hyperreal Matrix Vector
open scoped Matrix
set_option maxHeartbeats 500000


/--
# https://s3-us-west-2.amazonaws.com/openai-assets/research-covers/language-unsupervised/language_understanding_paper.pdf
-/
@[path]
private lemma main
  {n d_z l : ℕ}
-- given
  (Q K V : ℝ ^ [n, d_z]) :
-- imply
  (((Q * Kᵀ / √(d_z : ℝ) : ℝ* ^ [n, n]) +
      ((𝟙[n, n] : ℝ* ^ [n, n]).band_part l 0 - 1) * ∞).softmax *
      (V : ℝ* ^ [n, d_z])) ≈
    ↑([i < n] ((Q[i] ᵥ* K[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)]ᵀ /
        √(d_z : ℝ)).softmax ᵥ* V[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)]) :
        ℝ ^ [n, d_z]) := by
-- proof
  refine (XEqMulSoftmaxAdd_Mul_Infty_Stack_DivVecMulGetS_Slice_Add_1Sum (l := l)
    (Q * Kᵀ / √(d_z : ℝ)) V).trans (XEq.of.Eq ?_)
  refine congrArg
    (fun A : ℝ ^ [n, d_z] => (A : ℝ* ^ [n, d_z])) ?_
  ext i a
  let x := Q[i] ᵥ* K[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)]ᵀ / √(d_z : ℝ)
  let Vs := V[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)]
  change (x.exp ᵥ* Vs / x.exp.sum) a = (x.softmax ᵥ* Vs) a
  unfold Function.softmax
  simp only [Function.exp, Matrix.vecMul, dotProduct, Function.sum,
    finsum_eq_sum_of_fintype]
  change ((∑ j, Exp.exp (x j) * Vs j a) / (∑ j, Exp.exp (x j))) =
    ∑ j, (Exp.exp (x j) / (∑ j, Exp.exp (x j))) * Vs j a
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (div_mul_eq_mul_div₀ (Exp.exp (x j)) (Vs j a) (∑ j, Exp.exp (x j))).symm


-- created on 2023-06-18
-- updated on 2026-12-08
