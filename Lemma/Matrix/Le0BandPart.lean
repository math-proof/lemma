import Def.LinearAlgebra.Matrix.BandPart
import Initialize.Tactic.Attr.Basic
import Instance.LinearAlgebra.Matrix.Order
import Syntax.LinearAlgebra.Matrix.Ones
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Data.Matrix.Basic


/--
The band of an all-ones matrix is entrywise nonnegative: retained entries equal one and dropped
entries equal zero.
-/
@[path]
private lemma main
  [AddMonoidWithOne α]
  [PartialOrder α]
  [ZeroLEOneClass α]
-- given
  (n l u : ℕ) :
-- imply
  (𝟙[n, n] : Matrix (Fin n) (Fin n) α).band_part l u ≥ 0 := by
-- proof
  intro i j
  simp only [Matrix.band_part, Matrix.of_apply, Nat.cast_one]
  split_ifs
  ·
    exact zero_le_one
  ·
    exact le_rfl


-- created on 2026-11-29
-- updated on 2026-12-09
