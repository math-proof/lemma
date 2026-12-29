import Lemma.List.TailAppend.eq.AppendTail.of.GtLength_0
import Lemma.Nat.DivDiv.eq.Div_Mul
import Lemma.Nat.DivMod_Mul.eq.ModDiv
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Tensor.DataAppend.as.FlattenMap₂_CastS_SplitAtData
import Lemma.Tensor.DataOfVector.eq.FlattenMapData
import Lemma.Tensor.DataGet.as.GetSplitAtData.of.GtLength_0
import Lemma.Tensor.GetCast.as.Get.of.Eq.Eq
import Lemma.Tensor.GetToVector.eq.Get.of.GtLength_0
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Tensor.DataCast.as.Data.of.Eq
import Lemma.Vector.GetAppend.eq.Get.of.Lt
import Lemma.Vector.GetAppend.eq.Get_Sub.of.Lt_Add.Ge
import Lemma.Vector.GetCast.as.Get.of.Eq.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Fin List Nat Tensor Vector Set


/--
attribute generated:
- [path](?lemma=Tensor.DataAppend.as.OfVectorMap₂_CastS_ToVector.of.GtLength_0)
- [cast](?lemma=Tensor.DataAppend.eq.Cast_OfVectorMap₂_CastS_ToVector.of.GtLength_0)
-/
@[path, cast]
private lemma main
  {b_z : List ℕ}
-- given
  (h : b_z.length > 0)
  (A : Tensor α (b_z ++ m :: s))
  (B : Tensor α (b_z ++ n :: s)) :
-- imply
  have : ∀ k, (b_z ++ k :: s).tail = b_z.tail ++ k :: s := by
    intro k
    rw [TailAppend.eq.AppendTail.of.GtLength_0 h]
  have : ∀ k, (b_z ++ k :: s).headD 1 = b_z[0] := by
    intro k
    rw [HeadD.eq.Get_0.of.GtLength_0 (by simp)]
    rw [GetAppend.eq.Get.of.GtLength h]
  let A' : List.Vector (Tensor α (b_z.tail ++ m :: s)) b_z[0] := cast (by grind) A.toVector
  let B' : List.Vector (Tensor α (b_z.tail ++ n :: s)) b_z[0] := cast (by grind) B.toVector
  A ++ B ≃ Tensor.OfVector (List.Vector.map₂ HAppend.hAppend A' B') := by
-- proof
  intro h_tail h_head A' B'
  simp [A', B']
  apply SEq.of.SEqDataS.Eq
  ·
    rw [Cons_Append.eq.AppendCons]
    rw [EqCons_Tail.of.GtLength_0]
  ·
    rw [DataAppend.eq.Cast_FlattenMap₂_CastS_SplitAtData]
    apply SEq.of.All_EqGetS.Eq.fin
    ·
      intro i
      rw [GetCast.eq.Get.of.Eq.fin]
      ·
        simp
        rw [DataOfVector.eq.FlattenMapData]
        have h_i := i.isLt
        simp only [ProdAppend.eq.MulProdS] at h_i
        rw [ProdCons.eq.Mul_Prod] at h_i
        rw [MulAdd.eq.AddMulS] at h_i
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_i
        let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
        simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
        have h_i : i < b_z[0] * (b_z.tail ++ (m + n) :: s).prod := by
          rw [← ProdCons.eq.Mul_Prod]
          rw [Cons_Append.eq.AppendCons]
          rw [EqCons_Tail.of.GtLength_0]
          grind
        let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_i
        let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
        simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
        rw [DataAppend.eq.Cast_FlattenMap₂_CastS_SplitAtData]
        rw [GetCast.eq.Get.of.Eq.fin (by grind)]
        have h_r' := r'.isLt
        simp only [ProdAppend.eq.MulProdS] at h_r'
        rw [ProdCons.eq.Mul_Prod] at h_r'
        rw [MulAdd.eq.AddMulS] at h_r'
        let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
        let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
        simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
        conv_lhs =>
          arg 1
          rw [GetCast.eq.Cast_Get.of.Eq.Eq.fin (h_n := by simp) (by simp)]
          arg 2
          rw [GetCast.eq.Cast_Get.of.Eq.Eq.fin (h_n := by simp) (by simp)]
        conv_rhs =>
          arg 1
          rw [GetCast.eq.Cast_Get.of.Eq.Eq.fin (h_n := by simp) (by simp)]
          arg 2
          rw [GetCast.eq.Cast_Get.of.Eq.Eq.fin (h_n := by simp) (by simp)]
        rw [GetCast.eq.Cast_Get.of.Eq.Eq.fin (h_s := by grind) (by grind)]
        conv_rhs =>
          arg 1
          arg 2
          rw [GetCast.eq.Cast_Get.of.Eq.Eq.fin (h_s := by grind) (by grind)]
        simp [h_r'_mod] at h_rₐ_mod
        simp [MulAdd.eq.AddMulS] at h_rₐ_mod
        simp [← h_r_mod] at h_rₐ_mod
        have h_rₐ_mod := Eq_Fin.of.EqVal h_rₐ_mod
        simp [h_rₐ_mod]
        have h_eq_q : ↑q = ↑q' * b_z.tail.prod + ↑qₐ := by
          simp [h_q'_div, h_qₐ_div, h_q_div, h_r'_mod]
          rw [← MulAdd.eq.AddMulS]
          rw [DivMod_Mul.eq.ModDiv.comm]
          rw [Div_Mul.eq.DivDiv.comm (c := b_z.tail.prod)]
          rw [EqAddMulDiv]
        by_cases h_r : r < m * s.prod <;>
        ·
          repeat rw [GetAppend.eq.Get.of.Lt.fin (by grind)]
          repeat rw [GetAppend.eq.Get_Sub.of.Lt_Add.Ge.fin (by omega)]
          repeat rw [GetCast.eq.Get.of.Eq.fin (by grind)]
          simp
          repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          simp
          rw [DataCast.eq.Cast_Data.of.Eq (by grind)]
          rw [GetCast.eq.Get.of.Eq.fin (by grind)]
          rw [GetToVector.eq.Get.of.GtLength_0 (by grind) (i := ⟨q', by rw [GetAppend.eq.Get.of.GtLength (by grind)]; grind⟩)]
          rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (by grind) (i := ⟨q', by grind⟩)]
          rw [GetCast.eq.Get.of.Eq.fin (by simp)]
          rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          simp
          apply congrArg
          simp [Add_Add.eq.AddAdd]
          rw [TailAppend.eq.AppendTail.of.GtLength_0 (by simpa)]
          rw [ProdAppend.eq.MulProdS]
          conv_rhs => rw [Mul_Mul.eq.MulMul]
          rw [ProdCons.eq.Mul_Prod]
          simp [← MulAdd.eq.AddMulS, h_eq_q]
      ·
        grind
    ·
      apply congrArg
      rw [Cons_Append.eq.AppendCons]
      rw [EqCons_Tail.of.GtLength_0]

@[path, cast]
private lemma ndarray
  {b_z : List ℕ}
-- given
  (h : b_z.length > 0)
  (A : NDArray α (b_z ++ m :: s))
  (B : NDArray α (b_z ++ n :: s)) :
-- imply
  have : ∀ k, (b_z ++ k :: s).tail = b_z.tail ++ k :: s := by
    intro k
    rw [TailAppend.eq.AppendTail.of.GtLength_0 h]
  have : ∀ k, (b_z ++ k :: s).headD 1 = b_z[0] := by
    intro k
    rw [HeadD.eq.Get_0.of.GtLength_0 (by simp)]
    rw [GetAppend.eq.Get.of.GtLength h]
  let A' : Fin b_z[0] → NDArray α (b_z.tail ++ m :: s) := cast (by grind) A.toVector
  let B' : Fin b_z[0] → NDArray α (b_z.tail ++ n :: s) := cast (by grind) B.toVector
  A ++ B ≃ NDArray.OfVector (Function.map₂ A' HAppend.hAppend B') := by
-- proof
  intro h_tail h_head A' B'
  cases b_z with
  | nil => simp at h
  | cons b0 bt =>
    apply SEq.of.SEqDataS.Eq.ndarray rfl
    refine ⟨rfl, heq_of_eq ?_⟩
    have hA' : A' = A.toVector := rfl
    have hB' : B' = B.toVector := rfl
    have hcast1 {p q : ℕ} (h : p = q) (f : Fin p → α) (j : Fin q) :
      cast (congrArg (fun k => Fin k → α) h) f j = f (Fin.cast h.symm j) := by
      subst h; rfl
    have hcast2 {p q r t : ℕ} (hp : p = q) (hr : r = t)
      (f : Fin p → Fin r → α) (i : Fin q) (j : Fin t) :
        cast (congrArg₂ (fun a b => Fin a → Fin b → α) hp hr) f i j =
          f (Fin.cast hp.symm i) (Fin.cast hr.symm j) := by
      subst hp; subst hr; rfl
    have hOut : (b0 :: bt).prod * ((m + n) * s.prod) = (b0 :: bt ++ (m + n) :: s).prod := by
      simp [List.prod_cons, Nat.mul_assoc]
    have hOut' : bt.prod * ((m + n) * s.prod) = (bt ++ (m + n) :: s).prod := by
      simp [List.prod_cons]
    have hRows : m * s.prod + n * s.prod = (m + n) * s.prod := by rw [Nat.add_mul]
    have hAtake : ((b0 :: bt ++ m :: s).take (b0 :: bt).length).prod = (b0 :: bt).prod := by simp
    have hAdrop : ((b0 :: bt ++ m :: s).drop (b0 :: bt).length).prod = m * s.prod := by simp
    have hBtake : ((b0 :: bt ++ n :: s).take (b0 :: bt).length).prod = (b0 :: bt).prod := by simp
    have hBdrop : ((b0 :: bt ++ n :: s).drop (b0 :: bt).length).prod = n * s.prod := by simp
    have hA'take : ((bt ++ m :: s).take bt.length).prod = bt.prod := by simp
    have hA'drop : ((bt ++ m :: s).drop bt.length).prod = m * s.prod := by simp
    have hB'take : ((bt ++ n :: s).take bt.length).prod = bt.prod := by simp
    have hB'drop : ((bt ++ n :: s).drop bt.length).prod = n * s.prod := by simp
    funext k
    have hSTpos : 0 < (bt ++ (m + n) :: s).prod := by
      by_contra h0
      have h0' : (bt ++ (m + n) :: s).prod = 0 := by omega
      have hk := k.isLt
      simp [List.prod_cons, h0'] at hk
    have hq : 0 < (m + n) * s.prod := by
      by_contra h0
      have h0' : (m + n) * s.prod = 0 := by omega
      have : (bt ++ (m + n) :: s).prod = 0 := by rw [← hOut', h0', Nat.mul_zero]
      omega
    have flatten_at {p q : ℕ} {f : Fin p → Fin q → α} {idx : Fin (p * q)}
      {i : Fin p} {j : Fin q} (h : idx.val = i.val * q + j.val) :
        Function.flatten f idx = f i j := by
      have hk : idx = finProdFinEquiv (i, j) := by
        apply Fin.ext
        simp [h, Nat.mul_comm, Nat.add_comm]
      simp [hk, Function.flatten, Equiv.symm_apply_apply]
    let j0 : Fin (bt ++ (m + n) :: s).prod :=
      ⟨k.val % (bt ++ (m + n) :: s).prod, Nat.mod_lt _ hSTpos⟩
    let idxL : Fin ((b0 :: bt).prod * ((m + n) * s.prod)) := Fin.cast hOut.symm k
    let idxR : Fin (bt.prod * ((m + n) * s.prod)) := Fin.cast hOut'.symm j0
    let ⟨iL, jL, h_idxL⟩ := Any_Eq_AddMul.Lt_Mul idxL.isLt
    let ⟨iR, jR, h_idxR⟩ := Any_Eq_AddMul.Lt_Mul idxR.isLt
    simp only [HAppend.hAppend, NDArray.OfVector, hA', hB', List.tail_cons]
    conv_rhs => simp only [Function.flatten, Function.map, Function.map₂, hA', hB', List.tail_cons, finProdFinEquiv, Equiv.symm, Equiv.coe_fn_mk, Fin.divNat, Fin.modNat]
    rw [hcast1 hOut, hcast1 hOut']
    change Function.flatten _ idxL = Function.flatten _ idxR
    rw [flatten_at (idx := idxL) (i := iL) (j := jL) h_idxL]
    rw [flatten_at (idx := idxR) (i := iR) (j := jR) h_idxR]
    rw [hcast1 hRows, hcast1 hRows]
    have hkA : k.val = iL.val * ((m + n) * s.prod) + jL.val := by
      exact (rfl : idxL.val = k.val).symm.trans h_idxL
    have h_idxR_val : idxR.val = k.val % (bt ++ (m + n) :: s).prod := by
      simp [idxR, j0]
    have hk_mod : k.val % (bt ++ (m + n) :: s).prod = iR.val * ((m + n) * s.prod) + jR.val :=
      h_idxR_val.symm.trans h_idxR
    have hmul : (bt ++ (m + n) :: s).prod * (k.val / (bt ++ (m + n) :: s).prod) =
        bt.prod * ((m + n) * s.prod) * (k.val / (bt ++ (m + n) :: s).prod) :=
      congrArg (· * (k.val / (bt ++ (m + n) :: s).prod)) hOut'.symm
    have hkB : k.val = (k.val / (bt ++ (m + n) :: s).prod * bt.prod + iR.val) * ((m + n) * s.prod) + jR.val := calc
      _ = (bt ++ (m + n) :: s).prod * (k.val / (bt ++ (m + n) :: s).prod) + k.val % (bt ++ (m + n) :: s).prod :=
        (Nat.div_add_mod k.val (bt ++ (m + n) :: s).prod).symm
      _ = bt.prod * ((m + n) * s.prod) * (k.val / (bt ++ (m + n) :: s).prod) + (iR.val * ((m + n) * s.prod) + jR.val) := by rw [hmul, hk_mod]
      _ = (k.val / (bt ++ (m + n) :: s).prod * bt.prod + iR.val) * ((m + n) * s.prod) + jR.val := by ring
    have h_jL : k.val % ((m + n) * s.prod) = jL.val := by
      rw [hkA, Nat.mul_comm iL.val ((m + n) * s.prod), Nat.mul_add_mod,
        Nat.mod_eq_of_lt jL.isLt]
    have h_iL : k.val / ((m + n) * s.prod) = iL.val := by
      rw [hkA, Nat.mul_comm iL.val ((m + n) * s.prod), Nat.mul_add_div hq,
        Nat.div_eq_of_lt jL.isLt, Nat.add_zero]
    have h_jR : k.val % ((m + n) * s.prod) = jR.val := by
      rw [hkB, Nat.mul_comm (k.val / (bt ++ (m + n) :: s).prod * bt.prod + iR.val)
        ((m + n) * s.prod), Nat.mul_add_mod, Nat.mod_eq_of_lt jR.isLt]
    have h_iR : k.val / ((m + n) * s.prod) =
        k.val / (bt ++ (m + n) :: s).prod * bt.prod + iR.val := by
      conv_lhs => rw [hkB]
      rw [Nat.mul_comm (k.val / (bt ++ (m + n) :: s).prod * bt.prod + iR.val)
        ((m + n) * s.prod), Nat.mul_add_div hq, Nat.div_eq_of_lt jR.isLt, Nat.add_zero]
    have h_j_eq : jR = jL := by
      apply Fin.ext
      exact h_jR.symm.trans h_jL
    have h_i_eq : iL.val = k.val / (bt ++ (m + n) :: s).prod * bt.prod + iR.val := by
      rw [← h_iL, h_iR]
    have split_lt : ∀ {S : List ℕ} {dd : ℕ} (ii : Fin (S.take dd).prod)
      (jj : Fin (S.drop dd).prod), ii.val * (S.drop dd).prod + jj.val < S.prod := by
      intro S dd ii jj
      rw [← List.prod_take_mul_prod_drop S dd]
      exact AddMul.lt.Mul ii jj
    have split_apply : ∀ {S : List ℕ} {dd : ℕ} (v : Fin S.prod → α)
      (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
        Function.splitAt v dd ii jj = v ⟨ii.val * (S.drop dd).prod + jj.val, split_lt ii jj⟩ := by
      intro S dd v ii jj
      exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
    have toVector_data {S : List ℕ} (X : NDArray α (b0 :: S)) (r : Fin b0) (j : Fin S.prod) :
      (X.toVector r).data j = X.data ⟨r.val * S.prod + j.val,
        AddMul.lt.Mul r j⟩ := by
      simp only [NDArray.toVector]
    rw [h_j_eq]
    let rowI : Fin b0 := ⟨k.val / (bt ++ (m + n) :: s).prod,
      (Nat.div_lt_iff_lt_mul hSTpos).mpr (by simpa [List.prod_cons] using k.isLt)⟩
    let A0 : NDArray α (b0 :: (bt ++ m :: s)) := A
    let B0 : NDArray α (b0 :: (bt ++ n :: s)) := B
    have hA_vec : (A0.toVector rowI).data = fun j : Fin (bt ++ m :: s).prod =>
        A0.data ⟨rowI.val * (bt ++ m :: s).prod + j.val,
          AddMul.lt.Mul rowI j⟩ := by
      funext j
      exact toVector_data A0 rowI j
    have hB_vec : (B0.toVector rowI).data = fun j : Fin (bt ++ n :: s).prod =>
        B0.data ⟨rowI.val * (bt ++ n :: s).prod + j.val,
          AddMul.lt.Mul rowI j⟩ := by
      funext j
      exact toVector_data B0 rowI j
    change Fin.append (cast (congrArg₂ (fun a b => Fin a → Fin b → α) hAtake hAdrop)
        (Function.splitAt A.data (b0 :: bt).length) iL)
        (cast (congrArg₂ (fun a b => Fin a → Fin b → α) hBtake hBdrop)
        (Function.splitAt B.data (b0 :: bt).length) iL) (Fin.cast hRows.symm jL) =
      Fin.append
        (cast (congrArg₂ (fun a b => Fin a → Fin b → α) hA'take hA'drop)
          (Function.splitAt (s := bt ++ m :: s) (A0.toVector rowI).data bt.length) iR)
        (cast (congrArg₂ (fun a b => Fin a → Fin b → α) hB'take hB'drop)
          (Function.splitAt (s := bt ++ n :: s) (B0.toVector rowI).data bt.length) iR)
        (Fin.cast hRows.symm jL)
    rw [hA_vec, hB_vec]
    if hj : jL.val < m * s.prod then
      have h_idx : Fin.cast hRows.symm jL = Fin.castAdd (n * s.prod) ⟨jL.val, hj⟩ := by
        apply Fin.ext
        simp
      rw [h_idx, Fin.append_left, Fin.append_left]
      rw [hcast2 hAtake hAdrop, hcast2 hA'take hA'drop]
      rw [split_apply, split_apply]
      simp only [A0]
      apply congrArg A.data
      apply Fin.ext
      simp only [Fin.val_cast]
      rw [hAdrop, hA'drop]
      have hSAprod : (bt ++ m :: s).prod = bt.prod * (m * s.prod) := by
        simp [List.prod_cons]
      rw [h_i_eq, hSAprod]
      ring
    else
      have hle : m * s.prod ≤ jL.val := Nat.le_of_not_lt hj
      have hlt : jL.val < m * s.prod + n * s.prod := calc
        _ < (m + n) * s.prod := jL.isLt
        _ = m * s.prod + n * s.prod := hRows.symm
      have hsub_lt : jL.val - m * s.prod < n * s.prod := by omega
      have h_idx : Fin.cast hRows.symm jL = Fin.natAdd (m * s.prod)
        ⟨jL.val - m * s.prod, hsub_lt⟩ := by
        apply Fin.ext
        simp
        omega
      rw [h_idx, Fin.append_right, Fin.append_right]
      rw [hcast2 hBtake hBdrop, hcast2 hB'take hB'drop]
      rw [split_apply, split_apply]
      simp only [B0]
      apply congrArg B.data
      apply Fin.ext
      simp only [Fin.val_cast]
      rw [hBdrop, hB'drop]
      have hSBprod : (bt ++ n :: s).prod = bt.prod * (n * s.prod) := by
        simp [List.prod_cons]
      rw [h_i_eq, hSBprod]
      ring


-- created on 2026-04-25
-- updated on 2026-12-28
