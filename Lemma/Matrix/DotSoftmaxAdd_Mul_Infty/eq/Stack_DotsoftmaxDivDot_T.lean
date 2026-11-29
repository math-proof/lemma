import Lemma.Matrix.DotSoftmaxAdd_Mul_Infty.eq.Stack_Dotsoftmax.of.Eq_Stack_Sub.Eq_Stack_Add
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix
open scoped Matrix
set_option maxHeartbeats 500000


/--
Causal attention with band lower reach `l`: the logits `QKᵀ/√d` are masked by the band
`(l - 1, 0)` and the resulting softmax is applied to `V`. Entrywise this is the masked
softmax average over the window `[i + 1 - l, i + 1)`,

\[
\left(\mathrm{softmax}(QK^{\top}/\sqrt d + (\Xi - 1)\infty)\,V\right)_{ia}
\approx
\sum_{i+1-l \le j < i+1}
  \frac{e^{Q_i\cdot K_j/\sqrt d}}{\sum_{i+1-l \le j' < i+1} e^{Q_i\cdot K_{j'}/\sqrt d}}\,V_{ja}.
\]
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
  ∀ i a,
    (((Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + (Ξ - 1) * ∞).softmax *
        Matrix.of fun (p : Fin n) (q : Fin d_z) => (V p q : ℝ*)) i a ≈
      ↑(∑ j : Fin n,
        (if decide ((i : ℕ) + 1 - l ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + 1) then
            Real.exp (A i j)
          else 0) /
        (∑ j' : Fin n,
          if decide ((i : ℕ) + 1 - l ≤ (j' : ℕ) ∧ (j' : ℕ) < (i : ℕ) + 1) then
              Real.exp (A i j')
            else 0) *
          V j a) := by
-- proof
  intro A Ξ i a
  exact DotSoftmaxAdd_Mul_Infty.eq.Stack_Dotsoftmax.of.Eq_Stack_Sub.Eq_Stack_Add
    (l := l) (u := 1) (β := fun i : Fin n => (i : ℕ) + 1 - l)
    (ζ := fun i : Fin n => (i : ℕ) + 1) rfl rfl A V i a


-- created on 2026-11-29
