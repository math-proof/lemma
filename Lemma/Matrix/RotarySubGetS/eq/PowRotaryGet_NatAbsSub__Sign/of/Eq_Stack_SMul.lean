import Lemma.Matrix.EqRotary01
import Lemma.Matrix.InvRotary.eq.TRotary
import Lemma.Matrix.RotaryNeg.eq.TRotary
import Lemma.Matrix.RotaryOn__SubGetS.eq.PowRotaryOn__Get_NatAbsSub__Sign.of.Eq_Stack_SMul
open Matrix


/--
For a linear angle schedule \(\theta_i = i \tau\), the relative rotation between tokens \(j\) and
\(i\) is the half-split rotary matrix of the signed relative position:
\(R(\theta_j - \theta_i) = R(\theta_{|j - i|})^{\operatorname{sgn}(j - i)}\).

The interleaved counterpart is
[the same identity](?lemma=Matrix.Rotary'SubGetS.eq.PowRotary'Get_NatAbsSub__Sign.of.Eq_Stack_SMul).
-/
@[path]
private lemma main
  {n d : ℕ}
  {τ : Fin d → ℝ}
  {θ : ℝ ^ [n, d]}
  {i j : Fin n}
-- given
  (hθ : θ = [i < n] ((i : ℝ) • τ)) :
-- imply
  Matrix.rotary (θ[j] - θ[i]) =
    Matrix.rotary θ[(⟨(j - i : ℤ).natAbs, by grind⟩ : Fin n)] ^ (j - i : ℤ).sign := by
-- proof
  simpa only [Matrix.rotary] using
    RotaryOn__SubGetS.eq.PowRotaryOn__Get_NatAbsSub__Sign.of.Eq_Stack_SMul
      (u := Fin.castAdd d) (v := Fin.natAdd d)
      (hneg := fun φ => by simpa only [Matrix.rotary] using RotaryNeg.eq.TRotary φ)
      (hinv := fun φ => by simpa only [Matrix.rotary] using InvRotary.eq.TRotary φ)
      (hzero := by simpa only [Matrix.rotary] using EqRotary01)
      hθ


-- created on 2026-11-28
