import Lemma.Matrix.BandPart.eq.Tril.of.Ge_Sub_1
import Syntax.LinearAlgebra.Matrix.Ones
import Syntax.Term.Pow_Prod
open Matrix
open scoped Matrix


/--
For an `m`-row all-ones matrix, the lower reach `m - 1` already admits every column below every
row, so any larger lower reach collapses the band to the plain lower triangle; the upper reach
is unrestricted.
-/
@[path]
private lemma main
  [AddMonoidWithOne α]
  {m n l u : ℕ}
-- given
  (h : l ≥ m - 1) :
-- imply
  (𝟙[m, n] : α ^ (m × n)).band_part l u =
    (𝟙[m, n] : α ^ (m × n)).tril u :=
-- proof
  BandPart.eq.Tril.of.Ge_Sub_1 (𝟙[m, n] : α ^ (m × n)) h


-- created on 2026-11-29
-- updated on 2026-12-25
