import Lemma.Matrix.BandPart.eq.BandPart_Min_Sub_1
import Syntax.LinearAlgebra.Matrix.Ones
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix
open scoped Matrix


/--
For an `m`-row all-ones matrix, the lower reach `m - 1` already admits every column below every
row, so any larger lower reach yields the same band; the upper reach is unrestricted.
-/
@[path]
private lemma main
  [AddMonoidWithOne α]
  {m n l u : ℕ}
-- given
  (h : l ≥ m - 1) :
-- imply
  (𝟙[m, n] : α ^ [m, n]).band_part l u =
    (𝟙[m, n] : α ^ [m, n]).band_part (m - 1) u :=
-- proof
  Nat.min_eq_right h ▸ BandPart.eq.BandPart_Min_Sub_1 (𝟙[m, n] : α ^ [m, n]) l u


-- created on 2026-11-29
-- updated on 2026-12-09
