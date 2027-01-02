import Lemma.List.ProdTail.eq.MulProdTakeTail
import Lemma.Nat.DivAdd.eq.AddDivS.Dvd
import Lemma.Nat.ModAddMul.eq.Mod
import Lemma.Nat.ModMod.eq.Mod.of.Dvd
import Lemma.Nat.LtMod.of.Lt_Mul
import Lemma.Nat.Ne_0.of.GtMul
import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.List.DropTail.eq.Drop
import Lemma.List.ProdTake.eq.MulGet_0ProdTakeTail_Sub_1.Gt_0.GtLength_0
import Lemma.List.Set_Add_1.eq.ConsGet_0SetTail.GtLength_0
import Lemma.List.TailSet.eq.SetTail.of.Gt_0
import Lemma.Tensor.DataOfVector.eq.FlattenMapData
import Lemma.Tensor.DataGet.as.GetSplitAtData.of.GtLength_0
import Lemma.Tensor.DataResize.as.FlattenMapSplitAtData
import Lemma.Tensor.GetToVector.eq.Get
import Lemma.Tensor.Length.eq.Get_0
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Lt_Mul
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetResize.eq.Ite_Get_Mod
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Def.Tensor.Tensor_Set.Nat.FinLength
open Bool List Nat Tensor Vector Fin
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.Resize.as.OfVectorMapToVector.of.GtVal_0)
- [cast](?lemma=Tensor.Resize.eq.Cast_OfVectorMapToVector.of.GtVal_0)
-/
@[path, cast]
private lemma main
  [Zero α]
  {s : List ℕ}
  {i : Fin s.length}
-- given
  (X : Tensor α s)
  (h_i : i.val > 0)
  (n : ℕ) :
-- imply
  X.resize i n ≃ Tensor.OfVector (X.toVector.map (·.resize ⟨i - 1, by grind⟩ n)) := by
-- proof
  match h_match : i with
  | ⟨0, h_i⟩ =>
    nomatch h_i
  | ⟨j + 1, h_i⟩ =>
    conv_lhs => unfold Tensor.resize
    simp
    apply SEq.of.SEqDataS.Eq
    ·
      rw [Set_Add_1.eq.ConsGet_0SetTail.GtLength_0 (by grind)]
      congr 1
      rw [HeadD.eq.Get_0.GtLength_0]
    ·
      simp
      apply SEqCast.of.SEq.Eq
      ·
        rwa [ProdSet.eq.MulProd_Mul_Prod.of.GtLength]
      ·
        rw [DataOfVector.eq.FlattenMapData]
        apply SEq.of.All_EqGetS.Eq.fin
        ·
          intro t
          have h_t := t.isLt
          have h_prodset := ProdSet.eq.MulProd_Mul_Prod.of.GtLength (by grind) n (i := j) (s := s.tail)
          erw [SetTail.eq.TailSet.of.Gt_0 (Nat.succ_pos j) s n] at h_prodset
          repeat rw [GetFlatten.eq.Get.of.Lt_Mul]
          ·
            simp
            have h_Xs := Length.eq.Get_0.list X i
            have h_t_div : t / (s.set (j + 1) n).tail.prod < s[0] := by
              apply LtDiv.of.Lt_Mul
              simp [ProdTake_Succ.eq.MulGet_0ProdTakeTail.GtLength_0 (by grind) j (s := s)] at h_t
              rw [MulMul.eq.Mul_Mul] at h_t
              convert h_t
              rw [TailSet.eq.SetTail.of.Gt_0 (by grind)]
              rw [EqSubAdd]
              rw [Drop.eq.DropTail]
              rw [ProdSet.eq.MulProd_Mul_Prod.of.GtLength (by grind)]
            rw [GetToVector.eq.Get.fin (i := ⟨t / (s.set (j + 1) n).tail.prod, by grind⟩)]
            rw [DataResize.eq.Cast_FlattenMapSplitAtData]
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              rw [GetFlatten.eq.Get.of.Lt_Mul]
              ·
                simp [GetResize.eq.Ite_Get_Mod.fin]
                split_ifs with h? h' h'
                ·
                  simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                  rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (i := ⟨t / (s.set (j + 1) n).tail.prod, by grind⟩) (by grind)]
                  rw [GetCast.eq.Get.of.Eq.fin (by simp)]
                  simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                  congr 1
                  simp
                  set T := (s.set (j + 1) n).tail.prod
                  set q := t / T
                  set r := t % T
                  rw [(EqAddMulDiv ↑t T).symm]
                  simp only [q, r, T, h_prodset]
                  rw [DropTail.eq.Drop]
                  rw [ProdTail.eq.MulProdTakeTail (d := j)]
                  conv_lhs =>
                    pattern (_ * (_ * _) + _) % _
                    rw [Mul_Mul.eq.MulMul]
                    rw [ModAddMul.eq.Mod]
                  conv_lhs =>
                    pattern (_ * (_ * _) + _) / _
                    rw [Mul_Mul.eq.MulMul]
                    rw [DivAdd.eq.AddDivS.Dvd (by simp)]
                    simp
                    rw [EqDivMul.of.Ne_0 (Ne_0.of.GtMul h_t)]
                  grind
                ·
                  rw [ModMod.eq.Mod.of.Dvd] at h'
                  .
                    omega
                  .
                    rw [h_prodset, DropTail.eq.Drop]
                    aesop
                ·
                  rw [ModMod.eq.Mod.of.Dvd] at h'
                  .
                    omega
                  .
                    rw [h_prodset, DropTail.eq.Drop]
                    aesop
                ·
                  rfl
              ·
                simp [h_prodset]
                apply LtMod.of.Lt_Mul (k := s[0])
                simp [Mul_Mul.eq.MulMul]
                rw [← ProdTake_Succ.eq.MulGet_0ProdTakeTail.GtLength_0 (by grind) j]
                simp [MulMul.eq.Mul_Mul]
            ·
              rw [ProdSet.eq.MulProd_Mul_Prod.of.GtLength (by grind)]
              simp
          ·
            rw [HeadD.eq.Get_0.GtLength_0 (by grind)]
            rw [ProdSet.eq.MulProd_Mul_Prod.of.GtLength (by grind)]
            simp [Mul_Mul.eq.MulMul]
            rw [MulGet_0ProdTakeTail.eq.ProdTake_Succ.GtLength_0]
            grind
          ·
            grind
        ·
          rw [HeadD.eq.Get_0.GtLength_0 (by grind)]
          rw [ProdSet.eq.MulProd_Mul_Prod.of.GtLength (by grind)]
          simp [Mul_Mul.eq.MulMul]
          left
          left
          rw [ProdTake.eq.MulGet_0ProdTakeTail_Sub_1.Gt_0.GtLength_0 (by grind) (by grind)]
          congr 1

@[path, cast]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
  {i : Fin s.length}
-- given
  (X : NDArray α s)
  (h_i : i.val > 0)
  (n : ℕ) :
-- imply
  X.resize i n ≃ NDArray.OfVector (fun r =>
    (X.toVector r).resize ⟨i - 1, by grind⟩ n) := by
-- proof
  cases s with
  | nil => nomatch i
  | cons a s =>
    cases i with
    | mk v hi =>
      cases v with
      | zero => simp at h_i
      | succ j =>
        change X.resize ⟨j + 1, hi⟩ n ≃ NDArray.OfVector (fun r =>
          (X.toVector r).resize ⟨j, by grind⟩ n)
        apply (SEq.is.Eq _ _).mpr
        apply congrArg (fun data => (⟨data⟩ : NDArray α (a :: s.set j n)))
        funext k
        simp only [List.headD, List.tail]
        simp only [NDArray.toVector, NDArray.resize]
        have hcastEval {m p : ℕ} (h : m = p) (v : Fin m → α) (q : Fin p) :
          cast (congrArg (fun z => Fin z → α) h) v q = v (q.cast h.symm) := by
          subst h
          rfl
        have hj : j < s.length := by simpa using hi
        have hprodR := MulProd_Mul_Prod.eq.ProdSet.of.GtLength
          hj n (s := s) (i := j)
        have hprodL := MulProd_Mul_Prod.eq.ProdSet.of.GtLength
          hi n (s := a :: s) (i := j + 1)
        rw [hcastEval hprodL]
        conv_rhs => dsimp only [Function.flatten, Function.map, finProdFinEquiv, Equiv.symm, Equiv.coe_fn_mk, Fin.divNat, Fin.modNat]
        rw [hcastEval hprodR]
        let U := (s.drop (j + 1)).prod
        let V := (s.drop j).prod
        let P := (s.take j).prod
        let T := P * (n * U)
        have hVL : ((a :: s).drop (j + 1)).prod = V := by
          simp only [List.drop_succ_cons]
          rfl
        have hUL : ((a :: s).drop (j + 1 + 1)).prod = U := by
          simp only [List.drop_succ_cons]
          rfl
        have hprodS : s.prod = P * V := by
          exact Prod.eq.MulProdS s j
        have htarget : a * T = ((a :: s).set (j + 1) n).prod := by
          rw [← hprodL]
          simp [T, U, P, Nat.mul_assoc]
        have hk : k.val < a * T := by
          simpa only [htarget] using k.isLt
        have hT : 0 < T := by
          by_contra h
          have hT0 : T = 0 := by omega
          rw [hT0, Nat.mul_zero] at hk
          omega
        let r : Fin a := ⟨k.val / T, (Nat.div_lt_iff_lt_mul hT).mpr hk⟩
        let c : Fin T := ⟨k.val % T, Nat.mod_lt _ hT⟩
        have hqc : k.val = r.val * T + c.val := by
          have := Nat.div_add_mod k.val T
          simpa [r, c, Nat.mul_comm] using this.symm
        have hc' : c.val < P * (n * U) := c.isLt
        let ⟨q, u, hqu⟩ := Any_Eq_AddMul.Lt_Mul hc'
        have htake : ((a :: s).take (j + 1)).prod = a * P := by
          simp [P]
        let a0 : Fin (a * P) := ⟨r.val * P + q.val,
          AddMul.lt.Mul r q⟩
        let aL : Fin ((a :: s).take (j + 1)).prod := Fin.cast htake.symm a0
        have h_kL : (Fin.cast hprodL.symm k).val =
            aL.val * (n * U) + u.val := by
          change k.val = (r.val * P + q.val) * (n * U) + u.val
          rw [hqc, hqu]
          simp only [T]
          ring
        have hflatL := GetFlatten.eq.Get.of.Eq_AddMul.fun
          (v := fun z => Function.resize (Function.splitAt X.data (j + 1) z)
            (n * ((a :: s).drop (j + 1 + 1)).prod)) h_kL
        simp only [GetElem.getElem] at hflatL
        apply Eq.trans hflatL
        have hresizeL := GetResize.eq.Ite_Get_Mod.fun
          (v := Function.splitAt X.data (j + 1) aL)
          (i := u)
        simp only [GetElem.getElem] at hresizeL
        apply Eq.trans hresizeL
        have hspos : 0 < (s.set j n).prod := by
          rwa [← hprodR]
        have hkR : k.val < a * (s.set j n).prod := by
          rwa [← hprodR]
        let rR : Fin a := ⟨k.val / (s.set j n).prod,
          (Nat.div_lt_iff_lt_mul hspos).mpr hkR⟩
        let cR : Fin (s.set j n).prod :=
          ⟨k.val % (s.set j n).prod, Nat.mod_lt _ hspos⟩
        have hprodT : T = (s.set j n).prod := by
          exact hprodR
        have hrR : rR = r := by
          apply Fin.ext
          change k.val / (s.set j n).prod = k.val / T
          rw [hprodT]
        have hcR : c.cast hprodR = cR := by
          apply Fin.ext
          change k.val % T = k.val % (s.set j n).prod
          rw [hprodT]
        have hcastC : Fin.cast hprodR.symm cR = c := by
          apply Fin.ext
          change k.val % (s.set j n).prod = k.val % T
          rw [hprodT]
        have hquR : cR.val = q.val * (n * U) + u.val := by
          change k.val % (s.set j n).prod = q.val * (n * U) + u.val
          rwa [← hprodT]
        have hquCast : (Fin.cast hprodR.symm cR).val = q.val * (n * U) + u.val := by
          exact hquR
        have hflatR := GetFlatten.eq.Get.of.Eq_AddMul.fun
          (v := fun z => Function.resize
            (Function.splitAt (X.toVector rR).data j z)
            (n * (s.drop (j + 1)).prod)) hquCast
        simp only [GetElem.getElem] at hflatR
        have hresizeR := GetResize.eq.Ite_Get_Mod.fun
          (v := Function.splitAt (X.toVector rR).data j q) (i := u)
        simp only [GetElem.getElem] at hresizeR
        have haL : aL.val = r.val * P + q.val := rfl
        split_ifs with h
        ·
          have hVpos : 0 < V := by
            by_contra hv
            have hv0 : V = 0 := by omega
            rw [hVL, hv0, Nat.div_zero, Nat.zero_mul] at h
            omega
          let jm0 : Fin V := ⟨u.val % V, Nat.mod_lt _ hVpos⟩
          let jm : Fin ((a :: s).drop (j + 1)).prod := jm0.cast hVL.symm
          have hsplitL := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
            (s := a :: s) (d := j + 1) (v := X.data) (i := aL) (j := jm)
          simp only [GetElem.getElem] at hsplitL
          apply Eq.trans hsplitL
          change _ = Function.flatten
            (fun z => Function.resize (Function.splitAt (X.toVector rR).data j z)
              (n * (s.drop (j + 1)).prod)) (Fin.cast hprodR.symm cR)
          symm
          apply Eq.trans hflatR
          apply Eq.trans hresizeR
          split_ifs with hR
          ·
            have hsplitR := GetSplitAt.eq.Get_AddMul_ProdDrop.fun
              (s := s) (d := j) (v := (X.toVector rR).data) (i := q) (j := jm0)
            simp only [GetElem.getElem] at hsplitR
            apply Eq.trans hsplitR
            rw [hrR]
            simp only [NDArray.toVector]
            apply congrArg X.data
            apply Fin.ext
            change r.val * s.prod + (q.val * (s.drop j).prod + u.val % (s.drop j).prod) =
              aL.val * ((a :: s).drop (j + 1)).prod + jm.val
            have hjm : jm.val = u.val % V := by
              exact congrArg (fun z => u.val % z) hVL
            suffices hright : aL.val * ((a :: s).drop (j + 1)).prod + jm.val =
                (r.val * P + q.val) * V + u.val % V by
              apply Eq.trans _ hright.symm
              rw [hprodS]
              simp only [V]
              ring
            have h₁ := congrArg
              (fun z => aL.val * ((a :: s).drop (j + 1)).prod + z) hjm
            have h₂ := congrArg (fun z => aL.val * z + u.val % V) hVL
            rw [haL]
            exact h₁.trans h₂
          ·
            have h' := h
            rw [hVL] at h'
            exact absurd h' hR
        ·
          change 0 = Function.flatten
            (fun z => Function.resize (Function.splitAt (X.toVector rR).data j z)
              (n * (s.drop (j + 1)).prod)) (Fin.cast hprodR.symm cR)
          symm
          apply Eq.trans hflatR
          apply Eq.trans hresizeR
          split_ifs with hR
          ·
            have h' := h
            rw [hVL] at h'
            exact absurd hR h'
          · rfl


-- created on 2026-07-10
-- updated on 2026-12-31
