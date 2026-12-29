import Def.LinearAlgebra.Matrix.BandPart
import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod
open Matrix
open scoped Matrix


/--
With default upper reach `u = 0` and unit dilation, `band_part l 0` is exactly the default
lower triangle `tril` (whose diagonal offset defaults to `0`) followed by the upper cut
`triu (-l)`: entries below the lower reach are zeroed and the divisibility mask is vacuous.
-/
@[path]
private lemma main
  [Zero α]
  {m n l : ℕ}
-- given
  (X : α ^ (m × n)) :
-- imply
  X.band_part l 0 = X.tril.triu (-l) := by
-- proof
  ext i j
  simp only [Matrix.band_part, Matrix.triu, Matrix.tril, Matrix.masked_fill,
    Matrix.of_apply, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega


-- created on 2026-12-26
