import Instance.Data.Tensor.Tensor
import Lemma.Tensor.ItemMul.eq.MulItemS
open Tensor


@[path]
private lemma main
  [Monoid α]
-- given
  (a : Tensor α []) :
-- imply
  a².item = a.item² := by
-- proof
  rw [pow_two, pow_two]
  change (Mul.mul a a).item = a.item * a.item
  exact ItemMul.eq.MulItemS a a

@[path]
private lemma ndarray
  [Monoid α]
-- given
  (a : NDArray α []) :
-- imply
  a².item = a.item² := by
-- proof
  rfl


-- created on 2026-09-07
-- updated on 2026-12-13
