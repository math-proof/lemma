import Lemma.Vector.SEq.SEq.SEqUFnS
import Def.Data.Tensor.Defs.Part3
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat
import Def.Data.Tensor.Defs
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual
open Bool Vector


@[path]
private lemma main
  [Add α] [Zero α]
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B)
  (i : ℕ) :
-- imply
  A.sum i ≃ B.sum i := by
-- proof
  apply SEq.SEq.SEqUFnS h

@[path]
private lemma ndarray
  [Add α] [Zero α]
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : A ＝ B)
  (i : ℕ) :
-- imply
  (A.sum i) ＝ (B.sum i) := by
-- proof
  change SEq _ _ at h ⊢
  apply SEq.SEq.SEqUFnS h


-- created on 2025-06-29
-- updated on 2026-12-15
