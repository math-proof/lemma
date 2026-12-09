import Def.LinearAlgebra.Matrix.BandPart
import Initialize.Tactic.Attr.Basic
import Lemma.Matrix.Lt0Sum_BandPartGet1.Le_AddSub_1
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Data.Matrix.Basic
import Syntax.LinearAlgebra.Matrix.Ones
open Matrix


/--
Every row of the undilated band of the square all-ones matrix has positive sum, since the band of a
square reaches the diagonal at least.
-/
@[path]
private lemma main
  [AddCommMonoidWithOne α]
  [PartialOrder α]
  [ZeroLEOneClass α]
  [IsOrderedCancelAddMonoid α]
  [NeZero (1 : α)]
  {n l u : ℕ}
-- given
  (i : Fin n) :
-- imply
  0 < ∑ j : Fin n, ((𝟙[n, n] : Matrix (Fin n) (Fin n) α).band_part l u) i j := by
-- proof
  have : NeZero n := ⟨Nat.ne_zero_of_lt i.isLt⟩
  apply Lt0Sum_BandPartGet1.Le_AddSub_1 (i := i)
  omega


-- created on 2026-12-09
