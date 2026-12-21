import Lemma.Tensor.MapMaskedFill.eq.MaskedFillMap.of.EqUFn0'0
import Def.Data.Tensor.Triu
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.MapTriu.eq.TriuMap.of.EqUFn0'0)
- [comm](?lemma=Tensor.TriuMap.eq.MapTriu.of.EqUFn0'0)
-/
@[path, comm]
private lemma main
  [Zero α]
  [Zero β]
  {f : α → β}
-- given
  (h_f : f 0 = 0)
  (X : Tensor α s)
  (d : ℤ) :
-- imply
  (X.triu d).map f = (X.map f).triu d := by
-- proof
  unfold Tensor.triu
  rw [MapMaskedFill.eq.MaskedFillMap.of.EqUFn0'0 h_f]

@[path, comm]
private lemma ndarray
  [Zero α]
  [Zero β]
  {f : α → β}
-- given
  (h_f : f 0 = 0)
  (X : NDArray α s)
  (d : ℤ) :
-- imply
  (X.triu d).map f = (X.map f).triu d := by
-- proof
  apply congrArg NDArray.mk
  funext k
  unfold NDArray.triu NDArray.masked_fill NDArray.map
  dsimp only
  split_ifs with h
  · rfl
  · exact h_f
  · rfl


-- created on 2026-07-29
-- updated on 2026-12-21
