import Lemma.List.ProdTake_1.eq.Get_0.of.GtLength_0
import Lemma.List.DivAddMul_Mul_ProdTail.lt.ProdTake.Lt_Mul_ProdTail.Lt_Get_0.GtLength_0
import Lemma.List.ModAddMulProdTail.lt.ProdDrop.of.Lt_Mul_ProdTail.GtGet_0.GtLength_0
import Lemma.List.Div_Mul_ProdDrop.lt.ProdTakeDrop_1Sub.Lt_Mul_ProdTail.Gt_0
import Lemma.List.ModProdDrop.lt.ProdDropDrop_1.of.Lt_Mul_ProdTail.GtVal_0
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop
import Lemma.Vector.Get.of.Eq.Lt
import Lemma.Nat.DivDiv.eq.Div_Mul
import Lemma.Nat.MulDiv.eq.Sub_Mod
import Lemma.List.ProdDrop.dvd.ProdTail.of.Gt_0
import Lemma.Nat.DivAdd.eq.AddDivS.of.Dvd
import Lemma.Nat.DivMul.eq.Mul_Div.of.Dvd
import Lemma.Nat.EqDivMul.of.Ne_0
import Lemma.Nat.ModAdd.eq.Mod.of.Dvd
import Lemma.Nat.AddAdd.eq.Add_Add
import Lemma.Nat.Add.is.Eq
import Lemma.Nat.Ge_Mod
open Vector List Nat


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (h_d : d > 0)
  (h_t : t < n * s.tail.prod)
  (v : List.Vector α s.prod) :
-- imply
  have := DivAddMul_Mul_ProdTail.lt.ProdTake.Lt_Mul_ProdTail.Lt_Get_0.GtLength_0 h_s h_i h_t d
  have := ModAddMulProdTail.lt.ProdDrop.of.Lt_Mul_ProdTail.GtGet_0.GtLength_0 h_s h_i h_t d
  have : i < (s.take 1).prod := by rwa [ProdTake_1.eq.Get_0.of.GtLength_0 h_s]
  have := Div_Mul_ProdDrop.lt.ProdTakeDrop_1Sub.Lt_Mul_ProdTail.Gt_0 h_d h_t
  have := ModProdDrop.lt.ProdDropDrop_1.of.Lt_Mul_ProdTail.GtVal_0 h_d h_t
  (v.splitAt d)[(i * (n * s.tail.prod) + t) / (n * (s.drop d).prod)][(i * (n * s.tail.prod) + t) % (s.drop d).prod] = ((v.splitAt 1)[i].splitAt (d - 1))[t / (n * (s.drop d).prod)][t % (s.drop d).prod] := by
-- proof
  intro h_it h_mod_it h_i' h_t' h_mod_t
  repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop]
  apply Get.of.Eq.Lt.nat
  simp
  rw [EqAddSub.of.Ge (by linarith)]
  rw [Div_Mul.eq.DivDiv]
  rw [MulDiv.eq.Sub_Mod]
  have := Dvd_Mul.left n s.tail.prod
  have := Gt_0.of.GtMul.left h_t
  have := ProdDrop.dvd.ProdTail.of.Gt_0 h_d s
  rw [DivAdd.eq.AddDivS.of.Dvd]
  ·
    rw [DivMul.eq.Mul_Div.of.Dvd (by assumption)]
    rw [EqDivMul.of.Ne_0.left (by linarith)]
    repeat rw [ModAdd.eq.Mod.of.Dvd.left]
    ·
      rw [Add_Add.eq.AddAdd]
      apply Add.of.Eq
      rw [SubAdd.eq.Add_Sub.of.Ge]
      ·
        apply Add.of.Eq.left
        rw [Div_Mul.eq.DivDiv]
        rw [MulDiv.eq.Sub_Mod]
      ·
        apply Ge_Mod
    ·
      repeat apply Dvd_Mul.of.Dvd
      assumption
    ·
      apply Dvd_Mul.of.Dvd
      assumption
  ·
    apply Dvd_Mul.of.Dvd
    assumption

@[path]
private lemma Fun
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (h_d : d > 0)
  (h_t : t < n * s.tail.prod)
  (v : Fin s.prod → α) :
-- imply
  have := DivAddMul_Mul_ProdTail.lt.ProdTake.Lt_Mul_ProdTail.Lt_Get_0.GtLength_0 h_s h_i h_t d
  have := ModAddMulProdTail.lt.ProdDrop.of.Lt_Mul_ProdTail.GtGet_0.GtLength_0 h_s h_i h_t d
  have : i < (s.take 1).prod := by rwa [ProdTake_1.eq.Get_0.of.GtLength_0 h_s]
  have := Div_Mul_ProdDrop.lt.ProdTakeDrop_1Sub.Lt_Mul_ProdTail.Gt_0 h_d h_t
  have := ModProdDrop.lt.ProdDropDrop_1.of.Lt_Mul_ProdTail.GtVal_0 h_d h_t
  (v.splitAt d)[(i * (n * s.tail.prod) + t) / (n * (s.drop d).prod)][(i * (n * s.tail.prod) + t) % (s.drop d).prod] = ((v.splitAt 1)[i].splitAt (d - 1))[t / (n * (s.drop d).prod)][t % (s.drop d).prod] := by
-- proof
  intro h_it h_mod_it h_i' h_t' h_mod_t
  repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop.fun]
  simp only [GetElem.getElem]
  apply congrArg v
  apply Fin.ext
  simp
  rw [EqAddSub.of.Ge (by linarith)]
  rw [Div_Mul.eq.DivDiv]
  rw [MulDiv.eq.Sub_Mod]
  have := Dvd_Mul.left n s.tail.prod
  have := Gt_0.of.GtMul.left h_t
  have := ProdDrop.dvd.ProdTail.of.Gt_0 h_d s
  rw [DivAdd.eq.AddDivS.of.Dvd]
  ·
    rw [DivMul.eq.Mul_Div.of.Dvd (by assumption)]
    rw [EqDivMul.of.Ne_0.left (by linarith)]
    repeat rw [ModAdd.eq.Mod.of.Dvd.left]
    ·
      rw [Add_Add.eq.AddAdd]
      apply Add.of.Eq
      rw [SubAdd.eq.Add_Sub.of.Ge]
      ·
        apply Add.of.Eq.left
        rw [Div_Mul.eq.DivDiv]
        rw [MulDiv.eq.Sub_Mod]
      ·
        apply Ge_Mod
    ·
      repeat apply Dvd_Mul.of.Dvd
      assumption
    ·
      apply Dvd_Mul.of.Dvd
      assumption
  ·
    apply Dvd_Mul.of.Dvd
    assumption


-- created on 2025-07-07
-- updated on 2026-12-09
