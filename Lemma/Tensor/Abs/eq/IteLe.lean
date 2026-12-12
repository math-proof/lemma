import Instance.Data.Tensor.Tensor
import Lemma.Tensor.ItemNeg.eq.NegItem
open Tensor


@[path]
private lemma main
  [AddGroup α] [LinearOrder α]
-- given
  (a : Tensor α []) :
-- imply
  |a| = if a.item ≤ -a.item then -a else a := by
-- proof
  rw [abs_eq_max_neg, max_def]
  simp only [
    show LE.le (self := (inferInstance : LinearOrder (Tensor α [])).toLE) a (-a) ↔
        a.item ≤ (-a).item from Iff.rfl,
    ItemNeg.eq.NegItem
  ]

@[path]
private lemma ndarray
  [AddGroup α] [LinearOrder α]
-- given
  (a : NDArray α []) :
-- imply
  |a| = if a.item ≤ -a.item then -a else a := by
-- proof
  rw [abs_eq_max_neg, max_def]
  simp only [
    show LE.le (self := (inferInstance : LinearOrder (NDArray α [])).toLE) a (-a) ↔
        a.item ≤ (-a).item from Iff.rfl,
    ItemNeg.eq.NegItem.ndarray
  ]


-- created on 2026-09-07
-- updated on 2026-12-11
