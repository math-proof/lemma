import Instance.Data.Tensor.Tensor
import Lemma.List.ProdTake_1.eq.Get_0.of.GtLength_0
import Lemma.List.GtProdTail_0.of.GtProd_0
import Lemma.Nat.LtDiv.of.Lt_Mul
import Lemma.Vector.GetSplitAt_1.eq.GetUnflattenCast
open Vector List Tensor Nat


/--
attribute generated:
- [path](?lemma=Tensor.GetData.eq.GetDataGet.of.GtProd.GtLength_0)
- [fin](?lemma=Tensor.GetData.eq.GetDataGet.of.GtProd.GtLength_0)
-/
@[path, fin]
private lemma main
-- given
  (h_s : s.length > 0)
  (h_i : s.prod > i)
  (X : Tensor α s) :
-- imply
  have h_prod := Prod.eq.Mul_ProdTail.of.GtLength_0 h_s
  have h_i_div : i / s.tail.prod < s[0] := by
    rw [h_prod] at h_i
    apply LtDiv.of.Lt_Mul h_i
  have : i / s.tail.prod < X.length := by
    rwa [← Length.eq.Get_0.of.GtLength_0 h_s X] at h_i_div
  have h_pos : s.tail.prod > 0 := GtProdTail_0.of.GtProd_0 (by grind)
  have := LtMod.of.Gt_0 h_pos i
  X.data[i]'(by simpa) = X[i / s.tail.prod].data[i % s.tail.prod] := by
-- proof
  intro h_prod
  simp [GetElem.getElem]
  simp [Tensor.get]
  unfold Tensor.toVector
  simp [GetElem.getElem]
  rw [GetCast.eq.Get.of.Eq.fin]
  .
    simp
    rw [GetSplitAt_1.eq.GetUnflattenCast.fin]
    rw [GetCast.eq.Get.of.Eq.fin]
    .
      rw [GetUnflatten.eq.Get_AddMul.fin]
      rw [GetCast.eq.Get.of.Eq.fin]
      .
        have := EqAddMulDiv i s.tail.prod
        simp
        grind
      .
        simpa [ProdTake_1.eq.Get_0.of.GtLength_0 h_s]
    .
      simp
  .
    apply ProdTake_1.eq.HeadD_1

@[path]
private lemma ndarray
-- given
  (h_s : s.length > 0)
  (h_i : s.prod > i)
  (X : NDArray α s) :
-- imply
  have h_prod := Prod.eq.Mul_ProdTail.of.GtLength_0 h_s
  have h_i_div : i / s.tail.prod < s[0] := by
    rw [h_prod] at h_i
    apply LtDiv.of.Lt_Mul h_i
  have h_i_lt_len : i / s.tail.prod < X.length := by
    rw [NDArray.length.eq_def]
    split
    · exact absurd h_s (Nat.not_lt_zero _)
    · exact h_i_div
  have h_pos : s.tail.prod > 0 := GtProdTail_0.of.GtProd_0 (by grind)
  have h_mod := LtMod.of.Gt_0 h_pos i
  X.data ⟨i, by simpa using h_i⟩ = (X[i / s.tail.prod]).data ⟨i % s.tail.prod, by
    simpa only [NDArray.length, List.length_cons, List.getElem_cons_zero] using h_mod⟩ := by
-- proof
  apply congrArg (fun k => X.data ⟨k, by
    have h_eq : i / s.tail.prod * s.tail.prod + i % s.tail.prod = i := EqAddMulDiv i s.tail.prod
    rw [h_eq]
    exact h_i⟩)
  exact EqAddMulDiv i s.tail.prod


-- created on 2026-04-08
-- updated on 2026-12-07
