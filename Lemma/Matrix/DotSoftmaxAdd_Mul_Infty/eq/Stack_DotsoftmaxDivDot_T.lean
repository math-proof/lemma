import Lemma.Matrix.XEqMulSoftmaxAdd_Mul_Infty_Stack_DivVecMulGetS_Slice_Add_1Sum
open Hyperreal Matrix Vector
open scoped Matrix
set_option maxHeartbeats 500000


/--
Causal attention with band lower reach `l`: masking the logits `QKᵀ/√d` by the band
`(l, 0)` and applying softmax to `V` gives, for every query row `i`, the
exponential-weighted average of the value rows in the sliding window
`[i - l, i + 1)`, normalised by the sum of those exponential weights.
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
    ↑([i < n] (((Q[i] ᵥ* (K[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)])ᵀ / √(d_z : ℝ)).exp ᵥ*
        V[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)]) /
      ((Q[i] ᵥ* (K[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)])ᵀ / √(d_z : ℝ)).exp).sum) :
        ℝ ^ [n, d_z]) := by
-- proof
  exact XEqMulSoftmaxAdd_Mul_Infty_Stack_DivVecMulGetS_Slice_Add_1Sum (l := l)
    (Q * Kᵀ / √(d_z : ℝ)) V


-- created on 2023-06-18
-- updated on 2026-12-07
