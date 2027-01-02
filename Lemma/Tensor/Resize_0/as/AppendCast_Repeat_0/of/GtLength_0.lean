import Mathlib.Data.Vector.MapLemmas
import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.List.Set_0.eq.Cons_Tail.of.GtLength_0
import Lemma.Nat.DivMulS.eq.Div.Ne_0
import Lemma.Nat.Ne_0.of.GtMul
import Lemma.Tensor.DataRepeat.as.FlattenMapSplitAtData
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Tensor.Resize0.eq.Zero
import Lemma.Tensor.EqAppend0S0
import Lemma.Vector.GetFlatten.eq.Get.of.Lt_Mul
import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Def.Tensor.Tensor_Set.Nat.FinLength
open Bool List Nat Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.Resize_0.as.AppendCast_Repeat_0.of.GtLength_0)
- [cast](?lemma=Tensor.Resize_0.eq.Cast_AppendCast_Repeat_0.of.GtLength_0)
-/
@[path, cast]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  X.resize ⟨0, by grind⟩ n ≃ Tensor.vstack (cast (congrArg (Tensor α) (by simp [Set_0.eq.Cons_Tail.of.GtLength_0 h])) (X.repeat ⟨0, h⟩ (n / s[0])) : Tensor α (n / s[0] * s[0] :: s.tail)) (0 : Tensor α (n % s[0] :: s.tail)) := by
-- proof
  unfold Tensor.resize
  simp
  match s with
  | [] =>
    nomatch h
  | k :: s =>
    simp
    apply SEq.of.SEqDataS.Eq (by simp [EqAddMulDiv])
    simp
    apply SEq_Cast.of.SEq.Eq
    ·
      simp [MulAdd.eq.AddMulS]
    ·
      apply SEqCast.of.SEq.Eq (by simp)
      rw [EqData0'0]
      apply SEq.of.All_EqGetS.Eq.fin
      ·
        intro t
        have h_t := t.isLt
        erw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := ⟨0, by grind⟩) (j := ⟨t, by grind⟩) (by grind)]
        erw [GetMap.eq.UFnGet.fin]
        simp [GetResize.eq.Ite_Get_Mod.fin]
        simp at h_t
        have h_ne_0 := Ne_0.of.GtMul h_t
        split_ifs with h_lt
        ·
          erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          simp
          rw [DivMulS.eq.Div.Ne_0 (by grind)] at h_lt
          erw [GetAppend.eq.Get.of.Lt.fin (i := t) _ (X.repeat 0 (n / k)).data]
          ·
            rw [DataRepeat.eq.Cast_FlattenMapSplitAtData]
            rw [GetCast.eq.Get.of.Eq.fin (by grind)]
            simp
            rw [GetFlatten.eq.Get.of.Lt_Mul (by simpa)]
            erw [GetMap.eq.UFnGet.fin]
            erw [List.Vector.get_map]
            simp [GetRepeat.eq.Get_Mod.fin]
            erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
            congr 1
            aesop
          ·
            simp
            grind
        ·
          rw [DivMulS.eq.Div.Ne_0 (by grind)] at h_lt
          erw [GetAppend.eq.Get_Sub.of.Lt_Add.Ge.fin (by grind) (by simpa [← Nat.add_mul, EqAddMulDiv])]
          rw [EqGet0_0.fin]
      ·
        simp [← Nat.add_mul, EqAddMulDiv]

@[path, cast]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (X : NDArray α s)
  (n : ℕ) :
-- imply
  X.resize ⟨0, by grind⟩ n ≃ NDArray.vstack
    (cast (congrArg (fun t => NDArray α t)
      (by simp [Set_0.eq.Cons_Tail.of.GtLength_0 h]))
      (X.repeat ⟨0, h⟩ (n / s[0])) :
      NDArray α (n / s[0] * s[0] :: s.tail))
    (0 : NDArray α (n % s[0] :: s.tail)) := by
-- proof
  cases s with
  | nil => nomatch h
  | cons k s =>
    if hk0 : k = 0 then
      subst k
      have hshape0 : (0 :: s).set (0 : Fin (0 :: s).length) n =
          (n / 0 * 0 + n % 0) :: s := by
        change (0 :: s).set 0 n = _
        rw [Set_0.eq.Cons_Tail.of.GtLength_0 h n]
        simp
      apply (SEq.is.SEqDataS.of.Eq.ndarray (A := X.resize ⟨0, h⟩ n)
        (B := NDArray.vstack
          (cast (congrArg (fun t => NDArray α t)
            (by simp [Set_0.eq.Cons_Tail.of.GtLength_0 h]))
            (X.repeat ⟨0, h⟩ (n / 0)) : NDArray α (n / 0 * 0 :: s))
          (0 : NDArray α (n % 0 :: s))) hshape0).mpr
      have hs0 : (0 :: s).prod = 0 := by
        simp only [List.prod_cons, Nat.zero_mul]
      have hX0 : X = 0 := by
        apply congrArg NDArray.mk
        funext i
        exact Fin.elim0 (Fin.cast hs0 i)
      have hA0 : (cast (congrArg (fun t => NDArray α t)
          (by simp [Set_0.eq.Cons_Tail.of.GtLength_0 h]))
          (X.repeat ⟨0, h⟩ (n / 0)) : NDArray α (n / 0 * 0 :: s)) = 0 := by
        apply congrArg NDArray.mk
        funext i
        exact Fin.elim0 (Fin.cast hs0 i)
      rw [hX0, Resize0.eq.Zero.ndarray]
      rw [hX0] at hA0
      rw [hA0]
      rw [EqAppend0S0.ndarray]
      apply SEq.of.All_EqGetS.Eq.fun (congrArg List.prod hshape0)
      intro i
      rfl
    else
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      let qN := n / k
      let rN := n % k
      have hqr : qN * k + rN = n := EqAddMulDiv n k
      have hshape : (k :: s).set 0 n = (qN * k + rN) :: s := by
        rw [Set_0.eq.Cons_Tail.of.GtLength_0 h]
        exact congrArg (fun z => z :: s) hqr.symm
      apply (SEq.is.SEqDataS.of.Eq.ndarray (A := X.resize ⟨0, h⟩ n)
        (B := NDArray.vstack
          (cast (congrArg (fun t => NDArray α t)
            (by simp [Set_0.eq.Cons_Tail.of.GtLength_0 h]))
            (X.repeat ⟨0, h⟩ qN) : NDArray α (qN * k :: s))
          (0 : NDArray α (rN :: s))) hshape).mpr
      apply SEq.of.All_EqGetS.Eq.fun (congrArg List.prod hshape)
      intro i
      have hprodL := MulProd_Mul_Prod.eq.ProdSet.of.GtLength h n
      have hprodL' : n * s.prod = ((k :: s).set 0 n).prod := by
        simpa only [List.take_zero, List.drop_succ_cons, List.drop_zero, List.prod_nil,
          Nat.one_mul] using hprodL
      if hsprod : s.prod = 0 then
        apply Fin.elim0 (Fin.cast _ i)
        rw [← hprodL']
        simp only [hsprod, Nat.mul_zero]
      else
        have hspos : 0 < s.prod := Nat.pos_of_ne_zero hsprod
        have hkprod : 0 < (k :: s).prod := by
          simp only [List.prod_cons]
          exact Nat.mul_pos hkpos hspos
        have hcastEval {m p : ℕ} (h : m = p) (v : Fin m → α) (q : Fin p) :
          cast (congrArg (fun z => Fin z → α) h) v q = v (q.cast h.symm) := by
          subst h
          rfl
        have hcastND {s₁ s₂ : List ℕ} (h : s₁ = s₂) (Y : NDArray α s₁) :
          (cast (congrArg (fun t => NDArray α t) h) Y : NDArray α s₂).data =
            cast (congrArg (fun z => Fin z → α) (congrArg List.prod h)) Y.data := by
          subst h
          rfl
        simp only [NDArray.resize]
        simp only [GetElem.getElem]
        rw [hcastEval hprodL]
        have h_i := (Fin.cast hprodL'.symm i).isLt
        let t := (Fin.cast hprodL'.symm i).val
        have ht : t < n * s.prod := by
          exact h_i
        let i0 : Fin ((k :: s).take 0).prod := ⟨0, by simp⟩
        let K : Fin (n * s.prod) := Fin.cast hprodL'.symm i
        have hK : K.val = i0.val * (n * s.prod) + K.val := by
          simp [i0]
        have hrow : Function.splitAt X.data 0 i0 = X.data := by
          funext j
          unfold Function.splitAt
          apply congrArg X.data
          apply Fin.ext
          simp [i0]
        have hflat := GetFlatten.eq.Get.of.Eq_AddMul.fun
          (v := fun z => Function.resize (Function.splitAt X.data 0 z) (n * s.prod)) hK
        simp only [GetElem.getElem] at hflat
        apply Eq.trans hflat
        have hresize := GetResize.eq.Ite_Get_Mod.fun (v := X.data) (i := K)
        simp only [GetElem.getElem] at hresize
        rw [hrow]
        apply Eq.trans hresize
        let A : NDArray α (qN * k :: s) :=
          cast (congrArg (fun t => NDArray α t)
            (by simp [Set_0.eq.Cons_Tail.of.GtLength_0 h]))
            (X.repeat ⟨0, h⟩ qN)
        let B : NDArray α (rN :: s) := 0
        let C := NDArray.vstack A B
        have hcut : n * s.prod / (k :: s).prod * (k :: s).prod =
            qN * k * s.prod := by
          have hdiv : n * s.prod / (k * s.prod) = qN :=
            DivMulS.eq.Div.Ne_0 hsprod
          simp only [List.prod_cons]
          rw [hdiv]
          ring
        split_ifs with hlt
        ·
          have hKlt : K.val < qN * k * s.prod := by
            dsimp only [K]
            rwa [hcut] at hlt
          have hKshape : K.val < (qN * k :: s).prod := by
            simp only [List.prod_cons]
            exact hKlt
          let jA : Fin (qN * k :: s).prod := ⟨K.val, hKshape⟩
          change X.data ⟨K.val % (k :: s).prod, _⟩ = C.data _
          unfold C NDArray.vstack
          conv_rhs => dsimp only
          have hvprod : ((qN * k + rN) :: s).prod =
              (qN * k :: s).prod + (rN :: s).prod := by
            simp only [List.prod_cons, Nat.add_mul]
          rw [hcastEval hvprod.symm]
          change X.data ⟨K.val % (k :: s).prod, _⟩ =
            Fin.append A.data B.data (Fin.castAdd (rN :: s).prod jA)
          rw [Fin.append_left]
          change X.data ⟨K.val % (k :: s).prod, _⟩ = A.data jA
          unfold A
          let d0 : Fin (k :: s).length := ⟨0, h⟩
          have hAset : (k :: s).set d0 (qN * (k :: s)[d0]) =
              (qN * k :: s) := by
            have hhead : (k :: s)[(⟨0, h⟩ : Fin (k :: s).length)] = k := rfl
            rw [hhead]
            rw [Set_0.eq.Cons_Tail.of.GtLength_0 h (qN * k)]
            simp only [List.tail_cons]
          rw [hcastND hAset]
          have hAprod : ((k :: s).set 0 (qN * k)).prod =
              (qN * k :: s).prod := by
            have hset := Set_0.eq.Cons_Tail.of.GtLength_0 h (qN * k)
            rw [hset]
            simp only [List.tail_cons]
          rw [hcastEval hAprod]
          have hrepraw := ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d0.isLt qN
          change ((k :: s).set 0 (qN * (k :: s)[0])).prod =
            ((k :: s).take 0).prod * (qN * ((k :: s).drop 0).prod) at hrepraw
          have hget0 : (k :: s)[0] = k := rfl
          rw [hget0] at hrepraw
          let T := (k :: s).prod
          have hrepSet : ((k :: s).set d0 (qN * k)).prod = qN * T := by
            simpa only [d0, hget0, List.set_cons_zero, List.take_zero, List.drop_zero,
              List.prod_nil, List.prod_cons, Nat.one_mul, T] using hrepraw
          conv_rhs => dsimp only [NDArray.repeat]
          let Krep0 : Fin ((k :: s).set 0 (qN * k)).prod :=
            Fin.cast hAprod.symm jA
          have hrepeatCast {m p : ℕ} (h : m = p) (Y : Fin m → α) (q : Fin p) :
            cast (congrArg (fun z => Fin z → α) h) Y q = Y (Fin.cast h.symm q) :=
            hcastEval h Y q
          rw [hrepeatCast hrepraw.symm]
          have hT : T = k * s.prod := by simp [T]
          have hKlt' : K.val < qN * T := by
            rw [hT]
            simpa only [Nat.mul_assoc] using hKlt
          have hqlt : K.val / T < qN := (Nat.div_lt_iff_lt_mul hkprod).mpr hKlt'
          let q : Fin qN := ⟨K.val / T, hqlt⟩
          let r : Fin T := ⟨K.val % T, Nat.mod_lt _ hkprod⟩
          have hKqr : K.val = q.val * T + r.val := by
            have hdiv := Nat.div_add_mod K.val T
            simpa [q, r, Nat.mul_comm] using hdiv.symm
          let i0r : Fin ((k :: s).take 0).prod := ⟨0, by simp⟩
          let Krep : Fin (qN * T) := Krep0.cast hrepSet
          have hKflat : Krep.val = i0r.val * (qN * T) + Krep.val := by
            have hv0 : Krep0.val = jA.val := jA.val_cast hAprod.symm
            have hv1 : Krep.val = Krep0.val := Krep0.val_cast hrepSet
            rw [hv1, hv0]
            change K.val = i0r.val * (qN * T) + K.val
            have hi0 : i0r.val = 0 := rfl
            rw [hi0, Nat.zero_mul, Nat.zero_add]
          have hflatRep := GetFlatten.eq.Get.of.Eq_AddMul.fun
            (m := ((k :: s).take 0).prod) (n := qN * T)
            (v := fun z => Function.repeat (Function.splitAt X.data 0 z) qN)
            (i := i0r) (j := Krep) hKflat
          simp only [GetElem.getElem] at hflatRep
          symm
          apply Eq.trans hflatRep
          have hrepeatRow := GetFlatten.eq.Get.of.Eq_AddMul.fun
            (v := Function.replicate qN (Function.splitAt X.data 0 i0r))
            (i := q) (j := r) hKqr
          simp only [GetElem.getElem] at hrepeatRow
          apply Eq.trans hrepeatRow
          change X.data ⟨K.val % T, _⟩ = Function.splitAt X.data 0 i0r r
          unfold Function.splitAt
          apply congrArg X.data
          apply Fin.ext
          simp [i0r]
          exact rfl
        ·
          have hKge : qN * k * s.prod ≤ K.val := by
            rw [← hcut]
            omega
          have hKltN : K.val < n * s.prod := ht
          have hsum : qN * k * s.prod + rN * s.prod = n * s.prod := by
            rw [← Nat.add_mul, hqr]
          have hjB : K.val - qN * k * s.prod < rN * s.prod := by omega
          have hjB' : K.val - qN * k * s.prod < (rN :: s).prod := by
            simpa only [List.prod_cons] using hjB
          let jB : Fin (rN :: s).prod := ⟨K.val - qN * k * s.prod, hjB'⟩
          change 0 = C.data _
          unfold C NDArray.vstack
          conv_rhs => dsimp only
          have hvprod : ((qN * k + rN) :: s).prod =
              (qN * k :: s).prod + (rN :: s).prod := by
            simp only [List.prod_cons, Nat.add_mul]
          rw [hcastEval hvprod.symm]
          have hshapeProd := congrArg List.prod hshape
          let iV : Fin ((qN * k + rN) :: s).prod := Fin.cast hshapeProd i
          have hidxB : iV.cast hvprod =
              Fin.natAdd (qN * k :: s).prod jB := by
            apply Fin.ext
            change K.val = (qN * k :: s).prod + (K.val - qN * k * s.prod)
            have hleft : (qN * k :: s).prod = qN * k * s.prod := by
              simp only [List.prod_cons]
            rw [hleft]
            exact (Nat.add_sub_of_le hKge).symm
          rw [hidxB]
          rw [Fin.append_right]
          rfl


-- created on 2026-07-09
-- updated on 2026-12-17
