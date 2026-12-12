import Lemma.Matrix.DotMulSRotary.eq.Dot_MulRotarySub
import Lemma.Matrix.EqMul.All_EqDotS_MulVec.Eq_1
import Lemma.Matrix.EqRotary01
open Matrix Real
open scoped Matrix Real


/--
Multiplying two half-split rotations adds their angles: \(R(\alpha) R(\beta) = R(\alpha + \beta)\).
The half-split rotation sends the zero angle to the identity and preserves the rotated dot product,
so this is additivity in the angle specialised to `Function.rotary`.
The [interleaved counterpart](?lemma=Real.Mul_Rotary'.eq.Rotary'Add) holds by the same argument.
-/
@[path]
private lemma main
  {d : ℕ}
-- given
  (α β : Fin d → ℝ) :
-- imply
  α.rotary * β.rotary = (α + β).rotary :=
-- proof
  EqMul.All_EqDotS_MulVec.Eq_1 (ℛ := Function.rotary) EqRotary01
    DotMulSRotary.eq.Dot_MulRotarySub α β


-- created on 2026-11-28
-- updated on 2026-12-12
