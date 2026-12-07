import Lemma.Matrix.DotSoftmaxAdd_Mul_Infty.eq.Stack_Dotsoftmax.of.Eq_Stack_Sub.Eq_Stack_Add
open Hyperreal Matrix Vector
open scoped Matrix
set_option maxHeartbeats 500000


/--
Causal attention with band lower reach `l`: masking the logits `QKᵀ/√d` by the band
`(l - 1, 0)` and applying softmax to `V` gives, for every query row `i`, the
exponential-weighted average of the value rows in the sliding window
`[i + 1 - l, i + 1)`, normalised by the sum of those exponential weights.
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  {n d_z : ℕ}
-- given
  (Q K V : ℝ ^ [n, d_z]) :
-- imply
  let A : ℝ ^ [n, n] := Q * Kᵀ / √(d_z : ℝ)
  let Ξ := (𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0
  (((A : ℝ* ^ [n, n]) + (Ξ - 1) * ∞).softmax *
      (V : ℝ* ^ [n, d_z])) ≈
    ↑([i < n] (A.exp[i][(i + 1 - l : ℕ):(i + 1 : ℕ)] ᵥ*
        V[(i + 1 - l : ℕ):(i + 1 : ℕ)] /
      A.exp[i][(i + 1 - l : ℕ):(i + 1 : ℕ)].sum) : ℝ ^ [n, d_z]) := by
-- proof
  intro A Ξ
  exact DotSoftmaxAdd_Mul_Infty.eq.Stack_Dotsoftmax.of.Eq_Stack_Sub.Eq_Stack_Add
    (l := l) (u := 1) A V


-- created on 2024-02-29
-- updated on 2026-12-06
