import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat
open Bool


/--
attribute generated:
- [path](?lemma=Tensor.DataSum.as.FlattenMapSplitAtData)
- [comm](?lemma=Tensor.FlattenMapSplitAtData.as.DataSum)
- [cast](?lemma=Tensor.DataSum.eq.Cast_FlattenMapSplitAtData)
-/
@[path, comm, cast]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α s)
  (i : ℕ) :
-- imply
  (X.sum i).data ≃ ((X.data.splitAt i).map fun x => (x.splitAt 1).sum).flatten := by
-- proof
  unfold Tensor.sum
  simp
  apply SEqCast.of.SEq.Eq (by simp; grind)
  rfl

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (X : NDArray α s)
  (i : ℕ) :
-- imply
  Function.SEq (X.sum i).data
    ((Function.splitAt X.data i).map fun x =>
      (List.ofFn (Function.splitAt (s := s.drop i) x 1)).sum).flatten := by
-- proof
  refine ⟨by simp; grind, ?_⟩
  exact cast_heq _ _


-- created on 2026-07-22
-- updated on 2026-12-29
