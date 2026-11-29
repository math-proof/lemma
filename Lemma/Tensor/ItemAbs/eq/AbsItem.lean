import Lemma.Tensor.Abs.eq.IteLe
import Def.Data.Tensor.Item
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.ItemAbs.eq.AbsItem)
- [comm](?lemma=Tensor.ItemAbs.eq.AbsItem)
-/
@[path, comm]
private lemma main
  [AddGroup α] [LinearOrder α]
-- given
  (a : Tensor α []) :
-- imply
  |a|.item = |a.item| := by
-- proof
  rw [Abs.eq.IteLe, abs_eq_max_neg, max_def]
  split_ifs <;> simp [ItemNeg.eq.NegItem]


-- created on 2026-09-07
