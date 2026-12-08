import Instance.Data.Tensor.Defs.Part2
import Def.Data.Tensor.Item
open Vector


@[path]
private lemma main
  [Mul α]
-- given
  (a b : Tensor α []) :
-- imply
  (Mul.mul a b).item = a.item * b.item := by
-- proof
  unfold Tensor.item
  exact GetMul.eq.MulGetS.fin a.data b.data ⟨0, Nat.zero_lt_one⟩

@[path]
private lemma ndarray
  [Mul α]
-- given
  (a b : NDArray α []) :
-- imply
  (Mul.mul a b).item = a.item * b.item := by
-- proof
  rfl


-- created on 2026-09-07
-- updated on 2026-12-08
