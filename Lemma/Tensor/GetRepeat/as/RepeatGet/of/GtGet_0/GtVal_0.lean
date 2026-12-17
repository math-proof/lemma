import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.GetSet.eq.Get_0.of.Gt_0.GtLength_0
import Lemma.List.ProdSet__Mul_Get.eq.Mul_Prod.of.GtLength
import Lemma.List.ProdTailSet.eq.Mul_ProdTailDrop.LtLength_0.Gt_0
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Tensor.GtLength.of.GtLength_0
import Lemma.Tensor.LengthRepeat.eq.Length.of.GtVal_0
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.Get
import Lemma.Vector.Get.of.Flatten.Lt.Lt.Eq.Eq
import Lemma.Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetMap.eq.UFnGet.of.Lt
import Lemma.Vector.GetRepeat_AddMul.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSplitAt.of.Lt_Mul_ProdTail.Gt_0.GtGet_0.GtLength_0
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.SEqFlattenSSplitAt.of.SEq
import Instance.Data.Tensor.Tensor
open Bool List Nat Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0)
- [fin](?lemma=Tensor.GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0.fin)
- [cast](?lemma=Tensor.GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtVal_0)
- [cast.fin](?lemma=Tensor.GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtVal_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  {d : Fin s.length}
-- given
  (h_d : d.val > 0)
  (h_i : i < s[0])
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  have := GtLength.of.GtLength_0 (by grind) X ⟨i, by grind⟩
  (X.repeat d n)[i]'(by rwa [LengthRepeat.eq.Length.of.GtVal_0 h_d]) ≃ X[i].repeat ⟨d - 1, by grind⟩ n := by
-- proof
  simp
  simp only [GetElem.getElem]
  unfold Tensor.repeat
  simp [Tensor.get]
  simp [Tensor.toVector]
  obtain ⟨X⟩ := X
  have h_s := Gt_0 d
  have h_d := Ge_1.of.Gt_0 h_d
  simp
  simp only [GetElem.getElem]
  rw [GetCast.eq.Get.of.Eq.fin]
  ·
    rw [GetMap.eq.UFnGet.of.Lt.fin]
    apply SEq.of.SEqDataS.Eq (by simp_all)
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp
    ·
      rw [MulProd_Mul_Prod.eq.Mul_Prod]
      rw [ProdSet__Mul_Get.eq.Mul_Prod.of.GtLength.fin]
    ·
      rw [GetCast_Map.eq.UFnGet.of.Eq.Lt.fin]
      ·
        simp
        apply SEq.of.All_EqGetS.Eq
        ·
          intro t
          have h_t := t.isLt
          have h_t : t < n * s.tail.prod := by
            convert h_t
            simp
            rwa [ProdTailSet.eq.Mul_ProdTail.LtLength_0.Gt_0]
          simp only [GetElem.getElem]
          rw [GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop.fin]
          rw [GetCast.eq.Get.of.Eq.fin]
          ·
            have h_t' : t < (s.tail.take (d - 1)).prod * (n * (s.tail.drop (d - 1)).prod) := by
              rwa [MulProd_Mul_Prod.eq.Mul_Prod s.tail n (d - 1)]
            obtain ⟨i', j', h_eq⟩ := Any_EqAddMul.of.Lt_Mul h_t'
            obtain ⟨h_i'_eq, h_j'_eq⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_eq.symm
            rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_eq.symm]
            simp [ProdTailSet.eq.Mul_ProdTail.LtLength_0.Gt_0 h_d]
            have h_it := AddMul.lt.Mul.of.Lt.Lt h_i h_t
            rw [Mul_Mul.eq.MulMul (a := s[0])] at h_it
            rw [MulMul.comm] at h_it
            rw [← Prod.eq.Mul_ProdTail.of.GtLength_0 (by linarith)] at h_it
            rw [mul_comm (a := s.prod)] at h_it
            rw [← MulProd_Mul_Prod.eq.Mul_Prod s n d] at h_it
            obtain ⟨i'', j'', h_eq⟩ := Any_EqAddMul.of.Lt_Mul h_it
            obtain ⟨h_i''_eq, h_j''_eq⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_eq.symm
            rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_eq.symm]
            have h_j' := j'.isLt
            obtain ⟨j_i', j_j', h_eq⟩ := Any_EqAddMul.of.Lt_Mul h_j'
            obtain ⟨h_j_i'_eq, h_j_j'_eq⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_eq.symm
            simp [GetRepeat_AddMul.eq.Get.of.Eq_AddMul.fin h_eq.symm]
            have h_j'' := j''.isLt
            obtain ⟨j_i'', j_j'', h_eq⟩ := Any_EqAddMul.of.Lt_Mul h_j''
            obtain ⟨h_j_i''_eq, h_j_j''_eq⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_eq.symm
            simp [GetRepeat_AddMul.eq.Get.of.Eq_AddMul.fin h_eq.symm]
            simp [Get]
            simp [h_i''_eq, h_j_j''_eq, h_j''_eq, h_i'_eq, h_j_j'_eq, h_j'_eq]
            simp [EqAddSub.of.Ge h_d]
            rw [GetSplitAt.of.Lt_Mul_ProdTail.Gt_0.GtGet_0.GtLength_0 h_s h_i h_d h_t X]
            apply Get.of.Flatten.Lt.Lt.Eq.Eq (by simp) (by simp)
            simp_all
            apply SEqFlattenSSplitAt.of.SEq
            ·
              apply SEq_Cast.of.Eq
              simp
            ·
              simp_all
          ·
            symm
            apply ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength
        ·
          simp
          rw [ProdTailSet.eq.Mul_ProdTailDrop.LtLength_0.Gt_0]
          repeat simp_all
      ·
        rw [ProdTake_1.eq.HeadD_1]
    ·
      rw [HeadD.eq.Get_0.of.GtLength_0 (by simpa)]
      rw [GetSet.eq.Get_0.of.Gt_0.GtLength_0 h_s h_d]
      rw [ProdTake_1.eq.Get_0.of.GtLength_0 (by simpa)]
      simp
      rw [GetSet.eq.Get_0.of.Gt_0.GtLength_0 h_s h_d]

@[path]
private lemma ndarray
  {d : Fin s.length}
-- given
  (h_d : d.val > 0)
  (h_i : i < s[0])
  (X : NDArray α s)
  (n : ℕ) :
-- imply
  have := GtLength.of.GtLength_0.ndarray (by grind) X ⟨i, by grind⟩
  (X.repeat d n)[i]'(by rwa [LengthRepeat.eq.Length.of.GtVal_0.ndarray h_d]) ≃ X[i].repeat ⟨d - 1, by grind⟩ n := by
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
  have hget_lt {a : ℕ} {s : List ℕ} (i0 : Fin a) (j : Fin s.prod) :
    i0.val * s.prod + j.val < (a :: s).prod := by
    simp only [List.prod_cons]
    exact AddMul.lt.Mul i0 j
  have hget_eval {a : ℕ} {s : List ℕ} (Y : NDArray α (a :: s)) (i0 : Fin a)
    (j : Fin s.prod) :
    (Y.get i0).data j = Y.data ⟨i0.val * s.prod + j.val, hget_lt i0 j⟩ := rfl
  have hsplit_lt {s : List ℕ} {d : ℕ} (q : Fin (s.take d).prod)
    (t : Fin (s.drop d).prod) : q.val * (s.drop d).prod + t.val < s.prod := by
    rw [Prod.eq.MulProdS s d]
    exact AddMul.lt.Mul q t
  have hrepeat_eval {s : List ℕ} (X : NDArray α s) (d : Fin s.length) (n : ℕ)
    (k : Fin (s.set d (n * s[d])).prod) (q : Fin (s.take d).prod) (p : Fin n)
    (t : Fin (s.drop d).prod)
    (hk : k.val = q.val * (n * (s.drop d).prod) + (p.val * (s.drop d).prod + t.val)) :
    (X.repeat d n).data k =
      X.data ⟨q.val * (s.drop d).prod + t.val, hsplit_lt q t⟩ := by
    let R := (s.drop d).prod
    let r : Fin (n * R) := ⟨p.val * R + t.val, AddMul.lt.Mul p t⟩
    have hprod := ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d.isLt n
    unfold NDArray.repeat
    dsimp only
    rw [hcast hprod.symm]
    have hk' : (Fin.cast hprod k).val = q.val * (n * R) + r.val := hk
    rw [hflat _ q r _ hk']
    have hrep : Function.repeat (Function.splitAt X.data d q) n r =
      Function.splitAt X.data d q t := by
      apply hflat (Function.replicate n (Function.splitAt X.data d q)) p t r
      exact rfl
    rw [hrep]
    unfold Function.splitAt
    congr 1
    apply Fin.ext
    simp only
    rw [Nat.mul_comm R q.val, Nat.add_comm t.val]
  cases s with
  | nil => exact d.elim0
  | cons a s =>
    obtain ⟨d, hd⟩ := d
    cases d with
    | zero => simp at h_d
    | succ d =>
      have hd' : d < s.length := by simp only [List.length_cons] at hd; omega
      let d' : Fin s.length := ⟨d, hd'⟩
      let dim : Fin (a :: s).length := ⟨d + 1, hd⟩
      let i0 : Fin a := ⟨i, h_i⟩
      have hdimval : (dim : ℕ) = d + 1 := rfl
      have hshape : (a :: s).set dim (n * (a :: s)[dim]) = a :: s.set d (n * s[d]) := by
        simp [hdimval]
      have hlenR : (X.repeat dim n).length = a := by
        simp only [NDArray.length]
        split <;> simp_all
      let iR : Fin (X.repeat dim n).length := ⟨i, by rwa [hlenR]⟩
      have hpred : d + 1 - 1 = d := by omega
      have hget : (a :: s).get ⟨d + 1, hd⟩ = s[d'] := rfl
      have hgetdim : (a :: s)[dim] = s[d] := rfl
      have hdrop : (a :: s).drop (d + 1) = s.drop d := by simp
      simp only [List.set_cons_succ, List.tail_cons]
      apply (SEq.is.Eq _ _).mpr
      apply ndarray_data_injective
      funext j
      change ((X.repeat dim n).get iR).data j = ((X.get i0).repeat d' n).data j
      have hgetL := hget_eval (Y := X.repeat dim n) iR j
      let Q := (s.take d).prod
      let R := (s.drop d).prod
      let P := (s.set d (n * (a :: s)[dim])).prod
      have hP : P = Q * (n * R) := by
        exact ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d'.isLt n
      have hQs : s.prod = Q * R := Prod.eq.MulProdS s d
      obtain ⟨q, r, hj⟩ := Any_EqAddMul.of.Lt_Mul
        (show j.val < Q * (n * R) from hP ▸ j.isLt)
      obtain ⟨p, t, hr⟩ := Any_EqAddMul.of.Lt_Mul r.isLt
      have hu_lt : q.val * R + t.val < s.prod := hsplit_lt q t
      let u : Fin s.prod := ⟨q.val * R + t.val, hu_lt⟩
      let v : Fin (a :: s).prod := ⟨i * s.prod + u.val, hget_lt i0 u⟩
      have hqf_lt : i * Q + q.val < ((a :: s).take (d + 1)).prod := by
        simp only [List.take_succ_cons, List.prod_cons]
        exact AddMul.lt.Mul i0 q
      let qf : Fin ((a :: s).take (d + 1)).prod := ⟨i * Q + q.val, hqf_lt⟩
      have hkLval : i * P + j.val = qf.val * (n * ((a :: s).drop dim).prod) + (p.val * ((a :: s).drop dim).prod + t.val) := by
        rw [hdimval, hdrop]
        simp only [qf]
        rw [hP, ← hj, ← hr]
        ring
      have hkLlt : i * P + j.val < ((a :: s).set dim (n * (a :: s)[dim])).prod := by
        have hshape : ((a :: s).set dim (n * (a :: s)[dim])).prod = a * P := by
          simp only [hdimval, List.set_cons_succ, List.prod_cons, P]
        rw [hshape]
        exact AddMul.lt.Mul i0 j
      let kL : Fin ((a :: s).set dim (n * (a :: s)[dim])).prod :=
        ⟨i * P + j.val, hkLlt⟩
      have hL := hrepeat_eval X dim n kL qf p t hkLval
      have hjr : j.val = q.val * (n * R) + (p.val * R + t.val) := by
        rw [hr, ← hj]
      have hR := hrepeat_eval (X.get i0) d' n j q p t hjr
      simp only [hdimval, hdrop] at hL
      simp only [d'] at hR
      have hLx : qf.val * R + t.val = v.val := by
        simp only [qf, v, u]
        rw [hQs]
        ring
      have hqfu_lt : qf.val * R + t.val < (a :: s).prod := by
        have hlt := AddMul.lt.Mul i0 u
        calc
          _ = i * s.prod + u.val := by
            simp only [qf, u]
            rw [hQs]
            ring
          _ < a * s.prod := hlt
      have hRx : X.data ⟨qf.val * R + t.val, hqfu_lt⟩ = (X.get i0).data u := by
        rw [hget_eval]
        congr 1
        apply Fin.ext
        exact hLx
      apply Eq.trans hgetL
      exact hL.trans (hRx.trans hR.symm)


-- created on 2025-07-05
-- updated on 2026-12-16
