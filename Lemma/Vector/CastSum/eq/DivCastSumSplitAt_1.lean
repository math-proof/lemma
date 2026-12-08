import Lemma.Vector.CastDiv.eq.DivCast.of.Eq
import Lemma.Vector.Div.eq.Mul_Inv
import Lemma.Vector.UnflattenDiv.eq.DivUnflatten_Replicate
import Lemma.Vector.SumMul.eq.MulSum
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.List.EraseIdx_0.eq.Drop_1
import Lemma.Vector.InvReplicate.eq.ReplicateInv
open Vector List Bool Rat


@[path]
private lemma main
  [DivisionSemiring α]
  {s : List ℕ}
-- given
  (x : List.Vector α s.prod)
  (n : α) :
-- imply
  have h := congrArg (fun s ↦ List.Vector α s.prod) (List.Drop_1.eq.EraseIdx_0 s)
  cast h ((x / n).splitAt 1).sum = cast h (x.splitAt 1).sum / n := by
-- proof
  unfold List.Vector.splitAt
  simp
  have h_prod := Prod.eq.MulProdS s 1
  rw [CastDiv.eq.DivCast.of.Eq.scalar h_prod]
  rw [UnflattenDiv.eq.DivUnflatten_Replicate]
  rw [Div.eq.Mul_Inv (A := List.Vector.replicate (s.drop 1).prod n)]
  rw [SumMul.eq.MulSum]
  ext i
  have h_s := Drop_1.eq.EraseIdx_0 s
  have h_s := UFn.of.Eq h_s List.prod
  rw [GetCast.eq.Get.of.Eq.fin h_s]
  rw [GetMul.eq.MulGetS.fin]
  rw [InvReplicate.eq.ReplicateInv]
  rw [EqGetReplicate]
  rw [GetDiv.eq.DivGet.fin]
  rw [GetCast.eq.Get.of.Eq.fin h_s]
  rw [Div.eq.Mul_Inv (b := n)]

@[path]
private lemma Fun
  [DivisionSemiring α]
  {s : List ℕ}
-- given
  (x : Fin s.prod → α)
  (n : α) :
-- imply
  have h := congrArg (fun t => Fin t.prod → α) (List.Drop_1.eq.EraseIdx_0 s)
  cast h ((x / n).splitAt 1).sum = cast h (x.splitAt 1).sum / n := by
-- proof
  have h_s := Drop_1.eq.EraseIdx_0 s
  have h_s := UFn.of.Eq h_s List.prod
  have h_point : ∀ k i, (x / n).splitAt 1 k i = x.splitAt 1 k i / n := fun _ _ => rfl
  let hc := congrArg (fun t => Fin t.prod → α) (Drop_1.eq.EraseIdx_0 s)
  funext j
  change cast hc ((x / n).splitAt 1).sum j = cast hc (x.splitAt 1).sum j / n
  rw [GetCast.eq.Get.of.Eq.fun.fun h_s]
  rw [GetCast.eq.Get.of.Eq.fun.fun h_s]
  rw [Sum.eq.Sum_Get.fun _]
  rw [Sum.eq.Sum_Get.fun _]
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [GetElem.fin_fin_apply]
  simp_rw [h_point]
  rw [Finset.sum_div]


-- created on 2025-09-21
-- updated on 2026-12-08
