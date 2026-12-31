import Lemma.Bool.SEq.is.EqCast.of.Eq
import Def.Tensor.Tensor_Set.Nat.FinLength
open Bool List Fin


/--
attribute generated:
- [path](?lemma=Tensor.DataRepeat.as.FlattenMapSplitAtData)
- [cast](?lemma=Tensor.DataRepeat.eq.Cast_FlattenMapSplitAtData)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
-- given
  (X : Tensor α s)
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.repeat d n).data ≃ ((X.data.splitAt d).map (·.repeat n)).flatten := by
-- proof
  apply SEq.of.Eq_Cast.Eq
  simp [Tensor.repeat]
  simp [ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d.isLt]

@[path, cast]
private lemma ndarray
  {s : List ℕ}
-- given
  (X : NDArray α s)
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  SEq (Vector := fun k => Fin k → α)
    (X.repeat d n).data
    ((Function.splitAt X.data d).map (·.repeat n)).flatten := by
-- proof
  apply SEq.of.Eq_Cast.Eq
  ·
    simp [NDArray.repeat]
    rfl
  ·
    simp [ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d.isLt]


-- created on 2025-11-18
-- updated on 2026-12-28
