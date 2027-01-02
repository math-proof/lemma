import Def.Tactic.Attr.NDArrayFin
import Lemma.Nat.Ne_0.of.GtMul
import Lemma.Nat.DivAdd.eq.AddDivS.Dvd
import Lemma.Nat.ModAddMul.eq.Mod
import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.DropTail.eq.Drop
import Lemma.List.GetSet.eq.Get_0.Gt_0.GtLength_0
import Lemma.List.ProdTake.eq.MulGet_0ProdTakeTail_Sub_1.Gt_0.GtLength_0
import Lemma.List.ProdTake_1.eq.Get_0.GtLength_0
import Lemma.List.TailSet.eq.SetTail.of.Gt_0
import Lemma.Tensor.GtLength.of.GtLength_0
import Lemma.Tensor.LengthResize.eq.Length.of.GtVal_0
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt
import Lemma.Vector.GetFlatten.eq.Get.of.Lt_Mul
import Lemma.Vector.GetResize.eq.Ite_Get_Mod
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Def.Tensor.Tensor_Set.Nat.FinLength
open Bool List Nat Tensor Vector


private lemma prodTail
-- given
  (s : List ℕ) (d : ℕ) :
-- imply
  s.tail.prod = (s.tail.take d).prod * (s.drop (d + 1)).prod := by
-- proof
  cases s
  · simp
  · simp [← List.prod_append, List.take_append_drop]

/--
attribute generated:
- [path](?lemma=Tensor.GetResize.as.ResizeGet.of.GtGet_0.GtVal_0)
- [fin](?lemma=Tensor.GetResize.as.ResizeGet.of.GtGet_0.GtVal_0.fin)
- [cast](?lemma=Tensor.GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0)
- [cast.fin](?lemma=Tensor.GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [Zero α]
  {d : Fin s.length}
-- given
  (h_d : d.val > 0)
  (h_i : i < s[0])
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  have := GtLength.of.GtLength_0 (by grind) X ⟨i, by grind⟩
  (X.resize d n)[i]'(by rwa [LengthResize.eq.Length.of.GtVal_0 h_d]) ≃ X[i].resize ⟨d - 1, by grind⟩ n := by
-- proof
  simp
  simp only [GetElem.getElem]
  unfold Tensor.resize
  simp [Tensor.get]
  simp [Tensor.toVector]
  obtain ⟨X⟩ := X
  have h_s := Gt_0 d
  have h_d := Nat.succ_le_of_lt h_d
  simp only [GetElem.getElem]
  rw [GetCast.eq.Get.of.Eq.fin]
  ·
    simp
    apply SEq.of.SEqDataS.Eq
    ·
      rw [SetTail.eq.TailSet.of.Gt_0 (by assumption)]
    ·
      simp
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
      ·
        simp
      ·
        rw [ProdSet.eq.MulProd_Mul_Prod.of.GtLength]
        grind
      ·
        rw [GetCast_Map.eq.UFnGet.of.Eq.Lt.fin]
        ·
          simp
          have h_prodset := ProdSet.eq.MulProd_Mul_Prod.of.GtLength (by grind) n (i := d - 1) (s := s.tail)
          rw [EqAddSub.of.Ge (by grind)] at h_prodset
          rw [SetTail.eq.TailSet.of.Gt_0 (by grind)] at h_prodset
          apply SEq.of.All_EqGetS.Eq
          ·
            intro t
            have h_t := t.isLt
            simp at h_t
            simp only [GetElem.getElem]
            rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              repeat rw [GetFlatten.eq.Get.of.Lt_Mul]
              ·
                simp
                simp only [GetResize.eq.Ite_Get_Mod.fin]
                simp
                split_ifs with h? h_lt h_lt'
                ·
                  simp only [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                  refine Eq.trans ?_ (GetCast.eq.Get.of.Eq.fin (by simp) ((X.splitAt 1).get ⟨i, by rwa [ProdTake_1.eq.Get_0.GtLength_0 h_s]⟩) _).symm
                  refine Eq.trans ?_ (GetSplitAt.eq.Get_AddMul_ProdDrop.fin (d := 1) X ⟨i, by rwa [ProdTake_1.eq.Get_0.GtLength_0 h_s]⟩ _).symm
                  congr 1
                  simp
                  rw [EqAddSub.of.Ge (by grind)]
                  simp at h_prodset
                  simp [h_prodset] at *
                  rw [prodTail _ (d - 1)]
                  rw [EqAddSub.of.Ge (by grind)]
                  rw [ProdDrop.eq.Mul_ProdDrop_Add_1.of.GtLength d.isLt]
                  conv_lhs =>
                    pattern (_ * (_ * _) + _) % _
                    rw [← _root_.mul_assoc]
                    rw [ModAddMul.eq.Mod]
                  conv_lhs =>
                    pattern (_ * (_ * _) + _) / _
                    rw [← _root_.mul_assoc]
                    rw [DivAdd.eq.AddDivS.Dvd (by simp)]
                    rw [Nat.EqDivMul.of.Ne_0 (Ne_0.of.GtMul h_t)]
                  grind
                ·
                  rw [h_prodset, ← _root_.mul_assoc] at h?
                  simp at h?
                  grind
                ·
                  rw [h_prodset, ← _root_.mul_assoc] at h?
                  simp at h?
                  grind
                ·
                  rfl
              ·
                rw [EqAddSub.of.Ge (by grind)]
                rw [TailSet.eq.SetTail.of.Gt_0 (by grind)] at h_t
                rw [ProdSet.eq.MulProd_Mul_Prod.of.GtLength (by grind)] at h_t
                convert h_t
                omega
              ·
                simp
                rw [Drop.eq.DropTail s d]
                rw [ProdTake.eq.MulGet_0ProdTakeTail_Sub_1.Gt_0.GtLength_0 h_s h_d]
                rw [_root_.mul_assoc]
                rw [TailSet.eq.SetTail.of.Gt_0 (by grind)]
                rw [← h_prodset]
                rw [SetTail.eq.TailSet.of.Gt_0 (by grind)]
                apply AddMul.lt.Mul.of.Lt.Lt h_i h_t
            ·
              rw [ProdSet.eq.MulProd_Mul_Prod.of.GtLength d.isLt]
          ·
            simp
            rw [EqAddSub.of.Ge (by grind)]
            rwa [Drop.eq.DropTail s d]
        ·
          rwa [ProdTake_1.eq.Get_0.GtLength_0]
        ·
          rw [ProdTake_1.eq.HeadD_1]
  ·
    rw [HeadD.eq.Get_0.GtLength_0 (by simpa)]
    rw [GetSet.eq.Get_0.Gt_0.GtLength_0 h_s h_d]
    rw [ProdTake_1.eq.Get_0.GtLength_0 (by simpa)]
    rw [GetSet.eq.Get_0.Gt_0.GtLength_0 h_s h_d]

@[path]
private lemma ndarray
  [Zero α]
  {d : Fin s.length}
-- given
  (h_d : d.val > 0)
  (h_i : i < s[0])
  (X : NDArray α s)
  (n : ℕ) :
-- imply
  have := GtLength.of.GtLength_0.ndarray (by grind) X ⟨i, by grind⟩
  (X.resize d n)[i]'(by rwa [LengthResize.eq.Length.of.GtVal_0.ndarray h_d]) ≃ X[i].resize ⟨d - 1, by grind⟩ n := by
-- proof
  have hcast {L M : ℕ} (h : M = L) (f : Fin M → α) (k : Fin L) :
    cast (congrArg (fun q => Fin q → α) h) f k = f (Fin.cast h.symm k) := by
    cases h
    rfl
  have hflat {m r : ℕ} (v : Fin m → Fin r → α) (q : Fin m) (z : Fin r)
    (K : Fin (m * r)) (hK : K.val = q.val * r + z.val) :
    Function.flatten v K = v q z := by
    have hK' : K = finProdFinEquiv (q, z) := by
      apply Fin.ext
      simp [hK, finProdFinEquiv]
      ring
    rw [hK']
    unfold Function.flatten
    simp
  have hget_lt {a : ℕ} {S : List ℕ} (i0 : Fin a) (k : Fin S.prod) :
    i0.val * S.prod + k.val < (a :: S).prod := by
    simp only [List.prod_cons]
    exact AddMul.lt.Mul i0 k
  have hget_eval {a : ℕ} {S : List ℕ} (Y : NDArray α (a :: S)) (i0 : Fin a)
    (k : Fin S.prod) :
    (Y.get i0).data k = Y.data ⟨i0.val * S.prod + k.val, hget_lt i0 k⟩ := rfl
  have hresize_eval {L : List ℕ} (Y : NDArray α L) (dim : Fin L.length)
    (q : Fin (L.take dim).prod) (z : Fin (n * (L.drop dim.succ).prod))
    (K : Fin (L.set dim n).prod)
    (hK : K.val = q.val * (n * (L.drop dim.succ).prod) + z.val) :
    (Y.resize dim n).data K =
      Function.resize (Function.splitAt Y.data dim q) (n * (L.drop dim.succ).prod) z := by
    have hprod := ProdSet.eq.MulProd_Mul_Prod.of.GtLength dim.isLt n
    unfold NDArray.resize
    dsimp only
    rw [hcast hprod.symm]
    exact hflat _ q z _ hK
  cases s with
  | nil => exact d.elim0
  | cons a S =>
    obtain ⟨d, hd⟩ := d
    cases d with
    | zero => simp at h_d
    | succ d =>
      have hd' : d < S.length := by simp only [List.length_cons] at hd; omega
      let d' : Fin S.length := ⟨d, hd'⟩
      let dim : Fin (a :: S).length := ⟨d + 1, hd⟩
      let i0 : Fin a := ⟨i, h_i⟩
      have hXlen : X.length = a := Length.eq.Get_0.of.GtLength_0.ndarray (by simp) X
      let iX : Fin X.length := ⟨i, by rwa [hXlen]⟩
      have hlenR : (X.resize dim n).length = a :=
        (LengthResize.eq.Length.of.GtVal_0.ndarray h_d X n).trans hXlen
      let iR : Fin (X.resize dim n).length := ⟨i, by rwa [hlenR]⟩
      let Q := (S.take d).prod
      let U := (S.drop (d + 1)).prod
      let V := (S.drop d).prod
      let R := n * U
      let T := S.prod
      let P := (S.set d n).prod
      have hT : T = Q * V := Prod.eq.MulProdS S d
      have hP : P = Q * R := by
        simpa only [P, Q, R, U, d'] using
          ProdSet.eq.MulProd_Mul_Prod.of.GtLength d'.isLt n
      apply (SEq.is.Eq _ _).mpr
      apply ndarray_data_injective
      funext j
      change ((X.resize dim n).get iR).data j = ((X.get iX).resize d' n).data j
      have hgetL := hget_eval (Y := X.resize dim n) iR j
      let jj : Fin P := j
      have hjlt : j.val < Q * R := hP ▸ j.isLt
      obtain ⟨q, z, hqz⟩ := Fin.Any_EqAddMul.Lt_Mul hjlt
      have hqf_lt : i * Q + q.val < ((a :: S).take (d + 1)).prod := by
        simp only [List.take_succ_cons, List.prod_cons]
        exact AddMul.lt.Mul i0 q
      let qf : Fin ((a :: S).take (d + 1)).prod := ⟨i * Q + q.val, hqf_lt⟩
      have hKshape : ((a :: S).set dim n).prod = a * P := by
        simp only [dim, List.set_cons_succ, List.prod_cons, P]
      have hKlt : i * P + j.val < ((a :: S).set dim n).prod := by
        rw [hKshape]
        exact AddMul.lt.Mul i0 jj
      let K : Fin ((a :: S).set dim n).prod := ⟨i * P + j.val, hKlt⟩
      have hgetL' : ((X.resize dim n).get iR).data j = (X.resize dim n).data K := by
        apply hgetL.trans
        apply congrArg (X.resize dim n).data
        apply Fin.ext
        exact congrArg (fun z => i * z + j.val) rfl
      have hKL : K.val = qf.val * R + z.val := by
        simp only [K, qf]
        rw [hP, ← hqz]
        ring
      have hL := hresize_eval X dim qf z K hKL
      have hjz : j.val = q.val * (n * (S.drop (d + 1)).prod) + z.val := by
        exact hqz.symm
      have hR := hresize_eval (X.get iX) d' q z jj hjz
      have hdrop : (a :: S).drop (dim : ℕ) = S.drop d := by simp [dim]
      have hgetX (u : Fin S.prod) : (X.get iX).data u =
          X.data ⟨i * S.prod + u.val, hget_lt i0 u⟩ := rfl
      suffices hrows : Function.splitAt X.data dim qf = Function.splitAt (X.get iX).data d' q by
        exact hgetL'.trans (hL.trans ((congrArg (fun f : Fin R → α => f z)
          (congrArg (fun row : Fin V → α => row.resize R) hrows)).trans hR.symm))
      ·
        funext u
        have hdrop' : ((a :: S).drop (dim : ℕ)).prod = V := congrArg List.prod hdrop
        let u' : Fin V := ⟨u.val, hdrop' ▸ u.isLt⟩
        change Function.splitAt X.data dim qf u = Function.splitAt (X.get iX).data d' q u'
        unfold Function.splitAt
        apply Eq.trans _ (hgetX _)
        congr 1
        apply Fin.ext
        have hleft := congrArg (fun z => u.val + z * (i * Q + q.val)) hdrop'
        change u.val + ((a :: S).drop (dim : ℕ)).prod * (i * Q + q.val) =
          iX.val * S.prod + (u'.val + (S.drop d).prod * q.val)
        calc
          _ = u.val + V * (i * Q + q.val) := hleft
          _ = iX.val * S.prod + (u'.val + V * q.val) := by
            rw [show S.prod = Q * V from hT]
            simp only [iX, u']
            ring

#ndarray_fin_providers ndarray


-- created on 2026-07-12
-- updated on 2026-12-31
