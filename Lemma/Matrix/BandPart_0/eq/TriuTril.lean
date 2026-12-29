import Def.LinearAlgebra.Matrix.BandPart
import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod
open Matrix
open scoped Matrix


/--
With default lower reach `l = 0` and unit dilation, `band_part 0 u` is exactly the upper
cut `tril u` (keeping entries on or below diagonal `u`) followed by the default upper
triangle `triu` (whose diagonal offset defaults to `0`): entries above the upper reach are
zeroed and the divisibility mask is vacuous.
-/
@[path]
private lemma main
  [Zero α]
  {m n u : ℕ}
-- given
  (X : α ^ (m × n)) :
-- imply
  X.band_part 0 u = (X.tril u).triu := by
-- proof
  ext i j
  simp only [Matrix.band_part, Matrix.triu, Matrix.tril, Matrix.masked_fill,
    Matrix.of_apply, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega


-- created on 2026-12-26
