import Lemma.Matrix.BandPartGet1.eq.BandPartGet1_Sub
import Lemma.Matrix.XEqMulSoftmaxAddDivMul_T_Sqrt_MulSub_1Infty_Stack_VecMulSoftmaxDivVecMul_TGet_Slice_Add
import Theorem.Matrix.EqGet.Type
open Hyperreal Matrix Vector
set_option maxHeartbeats 500000


/--
Causal attention with lower band reaching the start of the sequence: the masked softmax of
`QKᵀ/√d` applied to `V` agrees with the row-wise softmax of each query against the key prefix
up to `i`, applied to the matching value prefix.

\[
\left(\mathrm{softmax}(QK^{\top}/\sqrt d + (\Xi - 1)\infty)\,V\right)_{i}
\approx
\operatorname{softmax}\!\left(Q_i K_{\le i}^{\top}/\sqrt d\right) V_{\le i}.
\]
-/
@[path]
private lemma main
  [NeZero (n : ℕ)]
  {d_z : ℕ}
-- given
  (Q K V : ℝ ^ [n, d_z]) :
-- imply
  (((Q * Kᵀ / √(d_z : ℝ) : ℝ* ^ [n, n]) +
      ((𝟙[n, n] : ℝ* ^ [n, n]).band_part n 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax *
      (V : ℝ* ^ [n, d_z])) ≈
    ↑([i < n]
        (Q[i] ᵥ* K[:((i : ℕ) + 1 : ℕ)]ᵀ / √(d_z : ℝ)).softmax ᵥ*
          V[:((i : ℕ) + 1 : ℕ)] : ℝ ^ [n, d_z]) := by
-- proof
  simp only [BandPartGet1.eq.BandPartGet1_Sub]
  refine (XEqMulSoftmaxAddDivMul_T_Sqrt_MulSub_1Infty_Stack_VecMulSoftmaxDivVecMul_TGet_Slice_Add
    (l := n - 1) Q K V).trans (XEq.of.Eq ?_)
  refine congrArg (fun A : ℝ ^ [n, d_z] => (A : ℝ* ^ [n, d_z])) ?_
  refine congrArg Matrix.of ?_
  funext i
  have hnat : (i : ℕ) - (n - 1) = 0 := by omega
  rw [hnat, Int.natCast_zero]


-- created on 2023-06-18
-- updated on 2026-12-14
