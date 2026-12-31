import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Def.Tensor.Tensor.DvdProdS.ListNat
import Def.Tensor.Tensor_Set.Nat.FinLength
import Lemma.List.ProdSet__Mul_Get.eq.Mul_Prod.of.GtLength
import Lemma.List.Set_0.eq.Cons_Tail.of.GtLength_0
import Lemma.Nat.MulDivMul.eq.Mul
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Vector.GetRepeat.eq.Get_Mod
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Bool List Nat Tensor Vector Fin


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  X.repeat ⟨0, h_s⟩ n ≃ X.reshape (n * s[0] :: s.tail) (by simp [MulMul.eq.Mul_Mul, Prod.eq.Mul_ProdTail.of.GtLength_0 h_s]) := by
-- proof
  unfold Tensor.repeat Tensor.reshape
  simp
  apply SEq.of.SEqDataS.Eq
  ·
    rwa [Set_0.eq.Cons_Tail.of.GtLength_0]
  ·
    simp
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp
      rw [ProdSet__Mul_Get.eq.Mul_Prod.of.GtLength]
    ·
      rw [MulMul.eq.Mul_Mul, ← Prod.eq.Mul_ProdTail.of.GtLength_0 h_s]
      apply MulDivMul.eq.Mul
    ·
      apply SEq.of.All_EqGetS.Eq.fin
      ·
        intro i
        have h_i := i.isLt
        rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := ⟨0, by grind⟩) (j := ⟨i, by grind⟩) (by simp)]
        erw [GetMap.eq.UFnGet.fin]
        repeat rw [GetRepeat.eq.Get_Mod.fin]
        erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
        simp
      ·
        rw [MulMul.eq.Mul_Mul, ← Prod.eq.Mul_ProdTail.of.GtLength_0 h_s]
        simp [MulDivMul.eq.Mul]

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (X : NDArray α s)
  (n : ℕ) :
-- imply
  X.repeat ⟨0, h_s⟩ n ≃ X.reshape (n * s[0] :: s.tail) (by simp [MulMul.eq.Mul_Mul, Prod.eq.Mul_ProdTail.of.GtLength_0 h_s]) := by
-- proof
  let hd : Fin s.length := ⟨0, h_s⟩
  have hset : s.set hd (n * s[hd]) = n * s[0] :: s.tail := by
    exact Set_0.eq.Cons_Tail.of.GtLength_0 h_s (n * s[0])
  have hprod : (s.set hd (n * s[hd])).prod = (n * s[0] :: s.tail).prod := by
    rw [hset]
  apply (SEq.is.SEqDataS.of.Eq.ndarray
    (A := X.repeat hd n)
    (B := X.reshape (n * s[0] :: s.tail) _) hset).mpr
  apply SEq.of.All_EqGetS.Eq.fun hprod
  intro i
  if h0 : s.prod = 0 then
    have hdvd : s.prod ∣ (n * s[0] :: s.tail).prod := by
      simp [MulMul.eq.Mul_Mul, Prod.eq.Mul_ProdTail.of.GtLength_0 h_s]
    exact Fin.elim0 (Fin.cast (zero_dvd_iff.mp (by rwa [h0] at hdvd)) (Fin.cast hprod i))
  else
    simp only [NDArray.reshape, h0, dite_false]
    simp only [NDArray.repeat]
    have hprodRep : (s.set hd (n * s[hd])).prod =
        (s.take hd).prod * (n * (s.drop hd).prod) :=
      ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength hd.isLt n
    have hcastEval {m p : ℕ} (h : m = p) (v : Fin m → α) (j : Fin p) :
      cast (congrArg (fun k => Fin k → α) h) v j = v (j.cast h.symm) := by
      subst h
      rfl
    simp only [GetElem.getElem]
    rw [hcastEval hprodRep.symm]
    have h_i := i.isLt
    let k := Fin.cast hprodRep i
    change Function.flatten (fun j => Function.repeat (Function.splitAt X.data hd j) n) k = _
    have hk : k.val < (s.take hd).prod * (n * (s.drop hd).prod) := by
      exact k.isLt
    let ⟨a, b, h_ab⟩ := Any_Eq_AddMul.Lt_Mul hk
    have hflat := GetFlatten.eq.Get.of.Eq_AddMul.fun
      (v := fun j => Function.repeat (Function.splitAt X.data hd j) n) h_ab
    simp only [GetElem.getElem] at hflat ⊢
    rw [hflat]
    rw [GetRepeat.eq.Get_Mod.fun]
    have hpos : 0 < (s.drop hd).prod := by
      apply Nat.pos_of_ne_zero
      intro hdrop
      apply h0
      rw [Prod.eq.MulProdS s hd]
      simp [hdrop]
    have hsplit := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
      (s := s) (d := hd) (v := X.data) (i := a)
      (j := ⟨b.val % (s.drop hd).prod, Nat.mod_lt _ hpos⟩)
    simp only [GetElem.getElem] at hsplit
    rw [hsplit]
    have ha : a.val = 0 := by
      have := a.isLt
      simp [hd] at this
      omega
    have hiB : (Fin.cast hprod i).val = b.val := by
      change i.val = b.val
      simpa [ha, k] using h_ab
    apply congrArg X.data
    apply Fin.ext
    simp only [ha, hiB, Nat.zero_mul, Nat.zero_add, hd, List.drop_zero]


-- created on 2026-07-10
-- updated on 2026-12-17
