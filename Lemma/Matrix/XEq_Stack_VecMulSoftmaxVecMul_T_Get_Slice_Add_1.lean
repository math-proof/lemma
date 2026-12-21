import Lemma.Matrix.XEqMulSoftmaxAdd_Mul_Infty_Stack_DivVecMulGetS_Slice_Add_1Sum
import Theorem.Matrix.EqGet.Type
open Hyperreal Matrix Vector
open scoped Matrix
set_option maxHeartbeats 500000


/--
The query rows in `Q` already include the attention scale.

[language_understanding_paper](https://s3-us-west-2.amazonaws.com/openai-assets/research-covers/language-unsupervised/language_understanding_paper.pdf)
-/
@[path]
private lemma main
  {n d_z l : ℕ}
-- given
  (Q K V : ℝ ^ [n, d_z]) :
-- imply
  (((Q * Kᵀ : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part l 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax * (V : ℝ* ^ [n, d_z])) ≈
    ↑([i < n] ((Q[i] ᵥ* K[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)]ᵀ).softmax ᵥ* V[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)]) :
        ℝ ^ [n, d_z]) :=
-- proof
  XEqMulSoftmaxAdd_Mul_Infty_Stack_DivVecMulGetS_Slice_Add_1Sum (l := l) (Q * Kᵀ) V


-- created on 2023-06-18
-- updated on 2026-12-21
