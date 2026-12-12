import Lemma.Matrix.DotMulSRotary'.eq.Dot_MulRotary'Sub
import Lemma.Matrix.EqMul.All_EqDotS_MulVec.Eq_1
import Lemma.Matrix.EqRotary'01
open Matrix Real
open scoped Matrix Real


/--
Multiplying two interleaved rotations adds their angles: \(R'(\alpha) R'(\beta) = R'(\alpha + \beta)\).
The interleaved rotation sends the zero angle to the identity and preserves the rotated dot product,
so this is additivity in the angle specialised to `Function.rotary'`.
-/
@[path]
private lemma main
  {d : ℕ}
-- given
  (α β : Fin d → ℝ) :
-- imply
  α.rotary' * β.rotary' = (α + β).rotary' :=
-- proof
  EqMul.All_EqDotS_MulVec.Eq_1 (ℛ := Function.rotary') EqRotary'01
    DotMulSRotary'.eq.Dot_MulRotary'Sub α β


-- created on 2026-12-12
