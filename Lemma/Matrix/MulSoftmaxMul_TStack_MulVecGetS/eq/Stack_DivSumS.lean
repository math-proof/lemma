import Lemma.Matrix.EqRotary01
import Lemma.Matrix.EqRotary'01
import Lemma.Matrix.InvRotary.eq.TRotary
import Lemma.Matrix.InvRotary'.eq.TRotary'
import Lemma.Matrix.DotMulSRotary'.eq.Dot_MulRotary'Sub
import Lemma.Matrix.DotMulSRotary.eq.Dot_MulRotarySub
import Lemma.Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.Eq_1.All_Eq_Inv.All_EqDotS_MulVec
import Lemma.Matrix.Rotary'Neg.eq.TRotary'
import Lemma.Matrix.RotaryNeg.eq.TRotary
open Fin Matrix Real
open scoped Matrix
set_option maxHeartbeats 800000


/--
Rotary attention collapses to relative angles when each frequency row is linear in the token index.

The usual schedule is `θ[i][j] = λ * i / b ^ (j / d)`. Here that is weakened to `θ[i][j] = τ j * i`.
`Function.rotary` is the half-split rotation, with planes `(j, j + d)`.

The identity is stated without the `1 / √(2 * d)` temperature: in real application, `Q` is passed as
`Q / √(2 * d)`, so the scaling is absorbed into the query.
-/
@[path]
private lemma main
  {n d : ℕ}
  {τ : Fin d → ℝ}
-- given
  (Q K V : ℝ ^ [n, d + d]) :
-- imply
  let R (i : Fin n) := ((i : ℝ) • τ).rotary
  (([i < n] (R[i] *ᵥ Q[i])) *
      ([i < n] (R[i] *ᵥ K[i]))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        (Q[i] ⬝ᵥ R[(j - i : ℤ).natAbs] ^ (j - i : ℤ).sign *ᵥ K[j]).exp • V[j]) /
        ∑ j : Fin n,
          (R[i] *ᵥ Q[i] ⬝ᵥ R[j] *ᵥ K[j]).exp :=
-- proof
  MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.Eq_1.All_Eq_Inv.All_EqDotS_MulVec
    DotMulSRotary.eq.Dot_MulRotarySub
    (fun φ => (RotaryNeg.eq.TRotary φ).trans (InvRotary.eq.TRotary φ).symm) EqRotary01 Q K V

/--
Adjacent-pair form of the same identity. `Function.rotary'` rotates planes `(2j, 2j + 1)`.

As in `main`, the identity carries no `1 / √(2 * d)` temperature: in real application, `Q` is
passed as `Q / √(2 * d)`.
-/
@[path]
private lemma interleave
  {n d : ℕ}
  {τ : Fin d → ℝ}
-- given
  (Q K V : ℝ ^ [n, d + d]) :
-- imply
  let R (i : Fin n) := ((i : ℝ) • τ).rotary'
  (([i < n] (R[i] *ᵥ Q[i])) *
      ([i < n] (R[i] *ᵥ K[i]))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        (Q[i] ⬝ᵥ R[(j - i : ℤ).natAbs] ^ (j - i : ℤ).sign *ᵥ K[j]).exp • V[j]) /
        ∑ j : Fin n,
          (R[i] *ᵥ Q[i] ⬝ᵥ R[j] *ᵥ K[j]).exp :=
-- proof
  MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.Eq_1.All_Eq_Inv.All_EqDotS_MulVec
    DotMulSRotary'.eq.Dot_MulRotary'Sub
    (fun φ => (Rotary'Neg.eq.TRotary' φ).trans (InvRotary'.eq.TRotary' φ).symm) EqRotary'01 Q K V


-- created on 2023-06-09
-- updated on 2026-12-12
