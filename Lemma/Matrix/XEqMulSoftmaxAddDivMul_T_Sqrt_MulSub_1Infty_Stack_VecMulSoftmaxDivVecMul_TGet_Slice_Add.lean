import Lemma.Matrix.XEqMulSoftmaxAdd_Mul_Infty_Stack_DivVecMulGetS_Slice_Add_1Sum
import Theorem.Matrix.EqGet.Type
open Hyperreal Matrix Vector
open scoped Matrix
set_option maxHeartbeats 500000


/--
[language_understanding_paper](https://s3-us-west-2.amazonaws.com/openai-assets/research-covers/language-unsupervised/language_understanding_paper.pdf)
-/
@[path]
private lemma main
  {n d_z l : ℕ}
-- given
  (Q K V : ℝ ^ [n, d_z]) :
-- imply
  (((Q * Kᵀ / √(d_z : ℝ) : ℝ* ^ [n, n]) +
      ((𝟙[n, n] : ℝ* ^ [n, n]).band_part l 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax *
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
  have hrow :
    (Q * Kᵀ / √(d_z : ℝ))[i][((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)] = x := by
    funext t
    simp only [x, Function.getSliceFin, Matrix.getElem_apply]
    rfl
  change (((Q * Kᵀ / √(d_z : ℝ))[i][((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)].softmax ᵥ* Vs) a) =
    (x.softmax ᵥ* Vs) a
  rw [hrow]


-- created on 2023-06-18
-- updated on 2026-12-14
