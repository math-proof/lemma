import Instance.Data.Tensor.Tensor
import Lemma.Tensor.LengthRepeat.eq.Mul_Get_0.of.GtLength_0
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop
import Lemma.Vector.GetFlatten_AddMul.eq.Get.of.Lt.Lt
import Lemma.Vector.GetMap.eq.UFnGet.of.Lt
import Lemma.Vector.EqGetSplitAt_0'0
import Lemma.Vector.Get
import Lemma.Vector.GetRepeat.eq.Get_Mod.of.Lt_Mul
import Lemma.Nat.ModAddMul.eq.Mod
import Lemma.Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt
import Lemma.List.EqProdTakeSet__1.of.GtLength_0
import Lemma.List.AddMulAddMul_Get_0_ProdTail.lt.Mul_Prod.Lt_ProdTailSet_0Mul_Get.Lt.Lt_Get_0.GtLength_0
import Lemma.List.ProdSet__MulGet.eq.Mul_Prod.of.GtLength
open Tensor Vector List Bool Nat


/--
attribute generated:
- [path](?lemma=Tensor.GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0)
- [fin](?lemma=Tensor.GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0.fin)
- [cast](?lemma=Tensor.GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0)
- [cast.fin](?lemma=Tensor.GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
-- given
  (h_s : s.length > 0)
  (h_i : n * s[0] > i)
  (X : Tensor α s) :
-- imply
  have h_i : i < (X.repeat ⟨0, h_s⟩ n).length := by rwa [LengthRepeat.eq.Mul_Get_0.of.GtLength_0]
  have : i % s[0] < X.length := by
    rw [Length.eq.Get_0.of.GtLength_0 h_s]
    apply LtMod.of.Gt_0 ∘ Gt_0.of.GtMul
    assumption
  (X.repeat ⟨0, h_s⟩ n)[i] ≃ X[i % s[0]] := by
-- proof
  intros
  obtain ⟨q, r, h_qr⟩ := Fin.Any_Eq_AddMul.Lt_Mul h_i
  simp [h_qr, Nat.mod_eq_of_lt r.isLt]
  unfold Tensor.repeat
  simp
  simp only [GetElem.getElem]
  unfold Tensor.get
  unfold Tensor.toVector
  simp
  repeat rw [GetCast_Map.eq.UFnGet.of.Eq.Lt]
  ·
    apply SEq.of.SEqDataS.Eq
    ·
      apply TailSet_0.eq.Tail
    ·
      simp
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
      ·
        simp
      ·
        simp
      ·
        match X with
        | ⟨data⟩ =>
          simp
          apply SEq.of.All_EqGetS.Eq
          ·
            intro k
            have h_k := k.isLt
            simp at h_k
            have h_lt_add := AddMulAddMul_Get_0_ProdTail.lt.Mul_Prod.Lt_ProdTailSet_0Mul_Get.Lt.Lt_Get_0.GtLength_0 h_s r.isLt q.isLt h_k
            simp only [GetElem.getElem]
            rw [GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop.fin]
            have := GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop.fin
              (s := s) (d := 1) (i := r) (j := k)
              (by simp_all) (by simp_all [TailSet_0.eq.Tail]) data
            simp [this]
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              simp [TailSet_0.eq.Tail]
              simp [show (q * s[0] + r) * s.tail.prod + k = 0 * (n * s.prod) + (q * s[0] + r) * s.tail.prod + k by simp]
              simp only [AddAdd.eq.Add_Add]
              erw [GetFlatten_AddMul.eq.Get.of.Lt.Lt.fin (by grind)]
              ·
                erw [GetMap.eq.UFnGet.of.Lt.fin (by simp)]
                simp only [GetElem.getElem]
                conv_lhs => erw [EqGetSplitAt_0'0.fin data]
                conv_lhs => rw [Get]
                erw [GetRepeat.eq.Get_Mod.of.Lt_Mul h_lt_add]
                simp [Get]
                congr 1
                rw [MulAdd.eq.AddMulS]
                rw [_root_.mul_assoc]
                have h_prod := Prod.eq.Mul_ProdTail.of.GtLength_0 h_s
                rw [← h_prod]
                rw [AddAdd.eq.Add_Add]
                rw [ModAddMul.eq.Mod]
                apply Nat.mod_eq_of_lt
                have := AddMul.lt.Mul.of.Lt.Lt r.isLt h_k
                rw [TailSet_0.eq.Tail] at this
                convert this
              ·
                assumption
            ·
              simp [ProdSet__MulGet.eq.Mul_Prod.of.GtLength h_s n]
          ·
            simp [TailSet_0.eq.Tail]
  ·
    simp_all
  ·
    apply ProdTake_1.eq.HeadD_1
  ·
    convert AddMul.lt.Mul q r
    apply EqProdTakeSet__1.of.GtLength_0 h_s
  ·
    rw [EqProdTakeSet__1.of.GtLength_0 h_s]
    rw [HeadD.eq.Get_0.GtLength_0 (by grind)]
    rw [EqGetSet.of.GtLength h_s]

@[path, cast]
private lemma ndarray
-- given
  (h_s : s.length > 0)
  (h_i : n * s[0] > i)
  (X : NDArray α s) :
-- imply
  have h_i : i < (X.repeat ⟨0, h_s⟩ n).length := by rwa [LengthRepeat.eq.Mul_Get_0.of.GtLength_0.ndarray]
  have : i % s[0] < X.length := by
    rw [Length.eq.Get_0.of.GtLength_0.ndarray h_s]
    apply LtMod.of.Gt_0 ∘ Gt_0.of.GtMul
    assumption
  (X.repeat ⟨0, h_s⟩ n)[i] ≃ X[i % s[0]] := by
-- proof
  have hcast {L M : ℕ} (h : M = L) (f : Fin M → α) (k : Fin L) :
    cast (congrArg (fun q => Fin q → α) h) f k = f (Fin.cast h.symm k) := by
    cases h
    rfl
  have hflat {m n : ℕ} (v : Fin m → Fin n → α) (i : Fin m) (j : Fin n)
    (k : Fin (m * n)) (hk : k.val = i.val * n + j.val) :
    Function.flatten v k = v i j := by
    have hk' : k = finProdFinEquiv (i, j) := by
      apply Fin.ext
      simp [hk, finProdFinEquiv]
      ring
    rw [hk']
    unfold Function.flatten
    simp
  have hget_lt {a : ℕ} {s : List ℕ} (i0 : Fin a) (k : Fin s.prod) :
    i0.val * s.prod + k.val < (a :: s).prod := by
    simp only [List.prod_cons]
    exact AddMul.lt.Mul i0 k
  have hget_eval {a : ℕ} {s : List ℕ} (Y : NDArray α (a :: s)) (i0 : Fin a)
    (k : Fin s.prod) :
    (Y.get i0).data k = Y.data ⟨i0.val * s.prod + k.val, hget_lt i0 k⟩ := rfl
  cases s with
  | nil => simp at h_s
  | cons a s =>
    change n * a > i at h_i
    have hna : 0 < n * a := by omega
    have ha : 0 < a := by
      by_contra h
      have h0 : a = 0 := by omega
      simp [h0] at hna
    let d0 : Fin (a :: s).length := ⟨0, h_s⟩
    have hlenR : (X.repeat d0 n).length = n * a :=
      LengthRepeat.eq.Mul_Get_0.of.GtLength_0.ndarray h_s X n
    have hXlen : X.length = a := Length.eq.Get_0.of.GtLength_0.ndarray h_s X
    intro h_i' hmod
    have h_i_na : i < n * a := by rwa [hlenR] at h_i'
    have hmoda : i % a < a := by rwa [hXlen] at hmod
    obtain ⟨q, r, hqr⟩ := Any_EqAddMul.of.Lt_Mul h_i_na
    have hrval : i % a = r.val := by
      rw [← hqr, ModAddMul.eq.Mod, Nat.mod_eq_of_lt r.isLt]
    let rm : Fin a := ⟨i % a, hmoda⟩
    have hrm : r = rm := Fin.ext hrval.symm
    subst r
    let iR : Fin (X.repeat d0 n).length := ⟨i, h_i'⟩
    let T := (a :: s).prod
    have hraw := ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d0.isLt n
    have hprod : ((a :: s).set d0 (n * a)).prod = 1 * (n * T) := by
      have hp := ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength h_s n
      simpa only [d0, List.set_cons_zero, List.getElem_cons_zero, List.take_zero,
        List.prod_nil, List.drop_zero, one_mul, T] using hp
    have hTle : T ≤ (a :: s).prod := le_rfl
    have hrepeat0_eval (q : Fin n) (t : Fin T) (K : Fin ((a :: s).set d0 (n * a)).prod)
      (hK : K.val = q.val * T + t.val) :
      (X.repeat d0 n).data K = X.data ⟨t.val, Nat.lt_of_lt_of_le t.isLt hTle⟩ := by
      let rrep : Fin (n * T) := ⟨q.val * T + t.val, AddMul.lt.Mul q t⟩
      change (⟨cast (congrArg (fun k => Fin k → α) hraw.symm)
        (Function.flatten fun i => Function.repeat (Function.splitAt X.data d0 i) n)⟩ :
        NDArray α ((a :: s).set d0 (n * (a :: s)[d0]))).data K = _
      dsimp only
      rw [hcast hraw.symm]
      let i0 : Fin ((a :: s).take 0).prod := ⟨0, by simp⟩
      have hK' : (Fin.cast hraw K).val = i0.val * (n * T) + rrep.val := by
        simpa [i0, rrep] using hK
      change Function.flatten
        (fun i : Fin ((a :: s).take 0).prod => Function.repeat (Function.splitAt X.data 0 i) n)
        (Fin.cast hraw K) = _
      have hfl := hflat
        (fun i : Fin ((a :: s).take 0).prod => Function.repeat (Function.splitAt X.data 0 i) n)
        i0 rrep (Fin.cast hraw K) hK'
      have hsplit : Function.repeat (Function.splitAt X.data 0 i0) n rrep =
        Function.splitAt X.data 0 i0 t :=
        hflat (Function.replicate n (Function.splitAt X.data 0 i0)) q t rrep rfl
      apply hfl.trans
      apply Eq.trans hsplit
      unfold Function.splitAt
      congr 1
    apply (SEq.is.Eq _ _).mpr
    apply ndarray_data_injective
    funext k
    change ((X.repeat d0 n).get iR).data k = (X.get rm).data k
    have hgetL := hget_eval (Y := X.repeat d0 n) iR k
    let t : Fin T := ⟨rm.val * s.prod + k.val, AddMul.lt.Mul rm k⟩
    have hKlt : i * s.prod + k.val < (n * a :: s).prod := by
      simp only [List.prod_cons]
      exact AddMul.lt.Mul ⟨i, h_i_na⟩ k
    let K : Fin (n * a :: s).prod := ⟨i * s.prod + k.val, hKlt⟩
    have hgetL' : ((X.repeat d0 n).get iR).data k = (X.repeat d0 n).data K := by
      exact hgetL.trans (congrArg (X.repeat d0 n).data (Fin.ext (by simp [K, iR])))
    have hK : K.val = q.val * T + t.val := by
      simp only [K, T, t, List.prod_cons]
      rw [← hqr]
      ring
    apply hgetL'.trans
    apply Eq.trans (hrepeat0_eval q t K hK)
    exact (hget_eval X rm k).symm


-- created on 2025-07-10
-- updated on 2026-12-20
