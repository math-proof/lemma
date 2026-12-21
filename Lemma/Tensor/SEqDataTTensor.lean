import Lemma.List.LengthSlice.eq.Min
import Lemma.List.Permute__Neg1.eq.Swap.of.GtVal_0
import Lemma.List.ProdPermute.eq.Prod
import Lemma.List.TailPermute__Neg.eq.EraseIdx
import Lemma.Tensor.GetData.eq.GetDataGet.of.GtProd.GtLength_0
import Lemma.Tensor.GetPermuteTail.as.Select.of.GtGet.GtLength_0
import Lemma.Tensor.SEqPermute
import Lemma.Tensor.Permute__Neg.as.PermuteTail.of.Val.eq.SubLength_1
import Lemma.Vector.GetGetSlice.eq.Get.of.Eq.Eq.Eq.Eq
open Fin List Nat Tensor Vector Set Bool
set_option maxHeartbeats 200000


/--
attribute generated:
- [path](?lemma=Tensor.SEqDataTTensor)
- [cast](?lemma=Tensor.DataTTensor.eq.Cast)
-/
@[path, cast]
private lemma main
-- given
  (v : List.Vector α [n].prod) :
-- imply
  (⟨v⟩ : Tensor α [n, 1])ᵀ.data ≃ v := by
-- proof
  apply SEq.of.All_EqGetS.Eq.fin
  ·
    intro t
    have h_t := t.isLt
    conv_rhs at h_t =>
      simp
    unfold Tensor.T
    unfold Tensor.transpose
    simp
    rw [Permute.eq.Cast]
    have h_permute := EqPermute (0 : Fin 2) (s := [n, 1])
    have := GetData.eq.GetDataGet.of.GtProd.GtLength_0.fin (i := t.val) (α := α) (s := (([n, 1].permute (0 : Fin 2) 0).permute (1 : Fin 2) (-1)))
    simp at this
    erw [this]
    ·
      have h_tail_permute := TailPermute__Neg.eq.EraseIdx (d := ⟨1, by grind⟩) (s := ([n, 1].permute (0 : Fin 2) 0))
      simp at h_tail_permute
      have h_t : ↑t % (([n, 1].permute (0 : Fin 2) 0).permute (1 : Fin 2) (-1)).tail.prod = t := by
        erw [h_tail_permute]
        simp [h_permute]
        apply EqMod.of.Lt h_t
      simp [h_t]
      have h_0 : ↑t / (([n, 1].permute (0 : Fin 2) 0).permute (1 : Fin 2) (-1)).tail.prod = 0 := by
        simp
        right
        erw [h_tail_permute]
        simpa [h_permute]
      simp [h_0]
      have := Permute__Neg.eq.Cast_PermuteTail.of.Val.eq.SubLength_1 (by grind) (⟨v⟩ : Tensor α [n, 1]) (i := ⟨1, by grind⟩) (d := 1)
      simp at this
      erw [this]
      have := GetPermuteTail.eq.Cast_Select.of.GtGet.GtLength_0 (by grind) (by grind) (⟨v⟩ : Tensor α [n, 1]) (k := 0)
      simp at this
      erw [this]
      erw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
      erw [GetCast.eq.Get.of.Eq.fin]
      ·
        simp
        have h_t : t < (⟨0, ↑n * 1, 1⟩ : Slice).length (n * 1) * 1 := by
          simpa [LengthSlice.eq.Min]
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        fin_cases r
        erw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
        simp at h_qr
        erw [GetGetSlice.eq.Get.of.Eq.Eq.Eq.Eq.fin (by simp) (by simp) (by simp) (by simp) (j := ⟨0, by simp⟩)]
        erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
        simp [h_qr]
      ·
        simp_all [LengthSlice.eq.Min]
        erw [TailPermute__Neg.eq.EraseIdx]
        simp [h_permute]
    ·
      erw [List.length_permute]
      grind
    .
      erw [ProdPermute.eq.Prod]
      grind
  ·
    simp

@[path]
private lemma ndarray
-- given
  (v : Fin [n].prod → α) :
-- imply
  Function.SEq ((⟨v⟩ : NDArray α [n, 1]).T.data) v := by
-- proof
  let X : NDArray α [n, 1] := ⟨v⟩
  let XT : NDArray α [1, n] := X.T
  change Function.SEq XT.data v
  let s0 : List ℕ := [n, 1].permute (0 : Fin 2) 0
  have hs0 : s0 = [n, 1] := EqPermute (0 : Fin 2) (s := [n, 1])
  have hlen0 : s0.length = 2 := by simp [s0, List.length_permute]
  let i1 : Fin s0.length := ⟨1, by rw [hlen0]; decide⟩
  let Xc : NDArray α s0 := cast (congrArg (NDArray α) hs0) X
  let P1 : NDArray α (s0.permute i1 (-1)) := Xc.permute i1 (-1)
  have h_s0pos : s0.length > 0 := by rw [hlen0]; decide
  have h_k0 : 0 < s0[s0.length - 1] := by simp [hs0]
  have hP1shape : s0.permute i1 (-1) = [1, n] := by
    have h1 := Permute__Neg1.eq.Swap.of.GtVal_0 (s := s0) (i := i1) (by simp [i1])
    rw [h1]
    simp [hs0, i1]
  have hY1 : XT ≃ P1 := by
    show X.T ≃ P1
    unfold NDArray.T
    simp
    unfold NDArray.transpose
    exact SEqCast.of.SEq.Eq (h := hP1shape) (SEq.rfl P1)
  have h_pt : P1 ≃ Xc.permuteTail 2 :=
    Permute__Neg.as.PermuteTail.of.Val.eq.SubLength_1.ndarray
      (s := s0) (i := i1) (by simp [i1, hlen0]) Xc 1
  have h_pt0 : P1 ≃ Xc.permuteTail s0.length := by
    rwa [← hlen0] at h_pt
  have hTailLen : (Xc.permuteTail s0.length).length = s0[s0.length - 1] :=
    LengthPermuteTail.eq.Get.of.GtLength_0.ndarray h_s0pos Xc
  have hTail0 : (Xc.permuteTail s0.length).length > 0 := by
    rwa [hTailLen]
  have hP1len : P1.length > 0 := by
    have e1 := Length.of.SEq.ndarray h_pt0
    rwa [e1, hTailLen]
  have hXT0 : XT.length > 0 := by
    rwa [Length.of.SEq.ndarray hY1]
  have hrow1 : XT.get ⟨0, hXT0⟩ ≃ P1.get ⟨0, hP1len⟩ :=
    SEqGetS.of.SEq.GtLength.ndarray (h₀ := hXT0) hY1
  have hrow2 : P1.get ⟨0, hP1len⟩ ≃ (Xc.permuteTail s0.length).get ⟨0, hTail0⟩ :=
    SEqGetS.of.SEq.GtLength.ndarray (h₀ := hP1len) h_pt0
  have hSel0 := GetPermuteTail.as.Select.of.GtGet.GtLength_0.ndarray
    (s := s0) (k := 0) h_s0pos h_k0 Xc
  have hrow := SEq.trans hrow1 (SEq.trans hrow2 hSel0)
  have h_n : ([1, n] : List ℕ).prod = [n].prod := by simp
  apply SEq.of.All_EqGetS.Eq.fun h_n
  intro t
  simp only [GetElem.fin]
  have htn : t.val < n := by simpa [List.prod] using t.isLt
  have h_get := GetData.eq.GetDataGet.of.GtProd.GtLength_0.ndarray
    (i := t.val) (s := [1, n]) (by simp) t.isLt XT
  have ht_eq : (⟨t.val, t.isLt⟩ : Fin ([1, n] : List ℕ).prod) = t := Fin.ext rfl
  rw [← ht_eq]
  rw [h_get]
  have htailprod : ([1, n] : List ℕ).tail.prod = n := by simp
  have hdiv : t.val / n = 0 := Nat.div_eq_of_lt htn
  have hmod : t.val % n = t.val := Nat.mod_eq_of_lt htn
  simp only [htailprod, hdiv, hmod]
  have ndCastData_apply : ∀ {S S' : List ℕ} (h : S = S') (Y : NDArray α S) (j : Fin S'.prod),
      (cast (congrArg (NDArray α) h) Y).data j =
        Y.data (Fin.cast (congrArg List.prod h).symm j) := by
    intro S S' h Y j
    subst h
    rfl
  have hrow_eq := SEq.cast.comm (V := fun s : List ℕ => NDArray α s) hrow
  rw [hrow_eq]
  let j0 : Fin ([1, n] : List ℕ).tail.prod := ⟨t.val, by rwa [htailprod]⟩
  rw [ndCastData_apply hrow.left.symm (Xc.select ⟨s0.length - 1, by grind⟩ ⟨0, h_k0⟩) j0]
  have hsel := DataSelect.as.FlattenGetSliceSplitAtData.ndarray
    (X := Xc) (d := ⟨s0.length - 1, by grind⟩) (i := ⟨0, h_k0⟩)
  have hsel_eq := SEq.cast.comm (V := fun k => Fin k → α) hsel
  rw [hsel_eq]
  rw [GetCast.eq.Get.of.Eq.fun (h := hsel.left.symm)]
  let dLast : Fin s0.length := ⟨s0.length - 1, by grind⟩
  let depth : ℕ := dLast.val + 1
  let inn : ℕ := (s0.drop depth).prod
  let sl : Slice := ⟨(0 : ℤ), ((s0.take depth).prod : ℤ), (s0[dLast] : ℤ)⟩
  let m : ℕ := sl.length (s0.take depth).prod
  let F : Fin m → Fin inn → α :=
    Function.getSliceFin (Function.splitAt Xc.data depth) sl
  have h_kd : (0 : ℕ) < s0[dLast] := by simpa [dLast] using h_k0
  have h1 := List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp dLast.isLt h_kd
  have h2 : (s0.eraseIdx dLast).prod = ([1, n] : List ℕ).prod := by
    simp [dLast, hs0, List.eraseIdx, List.prod_cons]
  have h_mi : m * inn = ([1, n] : List ℕ).prod := h1.trans h2
  let t' : Fin (m * inn) := ⟨t.val, h_mi.symm ▸ t.isLt⟩
  change F.flatten t' = v[Fin.cast h_n ⟨t.val, t.isLt⟩]
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul t'.isLt
  have h_qr' : ↑t' = ↑q * inn + ↑r := h_qr
  have hflat := GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q) (j := r) (h_t := h_qr') F
  simp only [GetElem.getElem] at hflat
  have hflat' : F.flatten t' = F[q][r] := by simpa using hflat
  rw [hflat']
  show (Function.getSliceFin (Function.splitAt Xc.data (dLast.val + 1))
      (⟨(0 : ℤ), ((s0.take (dLast.val + 1)).prod : ℤ), (s0[dLast] : ℤ)⟩ : Slice))[q][r] =
    v[Fin.cast h_n ⟨t.val, t.isLt⟩]
  have h_slice := GetGetSlice.eq.Get.of.GtGet.GtLength.fun
    (s := s0) (d := dLast.val) (j := 0) dLast.isLt h_kd
    (v := Function.splitAt Xc.data depth) (i := q)
  simp only [GetElem.getElem] at h_slice
  simp only [GetElem.getElem]
  erw [h_slice]
  have split_lt : ∀ {S : List ℕ} {dd : ℕ} (ii : Fin (S.take dd).prod)
    (jj : Fin (S.drop dd).prod),
    ii.val * (S.drop dd).prod + jj.val < S.prod := by
    intro S dd ii jj
    rw [← List.prod_take_mul_prod_drop S dd]
    exact AddMul.lt.Mul ii jj
  have split_apply : ∀ {S : List ℕ} {dd : ℕ} (vv : Fin S.prod → α)
    (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
    Function.splitAt vv dd ii jj =
      vv ⟨ii.val * (S.drop dd).prod + jj.val, split_lt ii jj⟩ := by
    intro S dd vv ii jj
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun vv ii jj
  rw [split_apply]
  have peelData : ∀ {A B : List ℕ} (h : A = B) (Z : NDArray α B) (j : Fin A.prod),
      (cast (congrArg (NDArray α) h.symm) Z).data j =
        Z.data (Fin.cast (congrArg List.prod h) j) := by
    intro A B h Z j
    subst h
    rfl
  have peel : ∀ j : Fin s0.prod,
      Xc.data j = X.data (Fin.cast (congrArg List.prod hs0) j) :=
    fun j => peelData hs0 X j
  rw [peel]
  simp only [X]
  have ht' : (t' : ℕ) = t.val := rfl
  rw [ht'] at h_qr'
  apply congrArg v
  apply Fin.ext
  simp only [Fin.val_cast]
  have hstepG : ∀ h : dLast.val < s0.length, s0.get ⟨dLast.val, h⟩ = 1 := by
    intro h
    simp [dLast, hs0, List.get_eq_getElem]
  simp only [hstepG, Nat.mul_one, Nat.add_zero]
  rw [h_qr']

@[path, cast]
private lemma row
-- given
  (v : List.Vector α [1, n].prod) :
-- imply
  (⟨v⟩ : Tensor α [1, n])ᵀ.data ≃ v := by
-- proof
  apply SEq.of.All_EqGetS.Eq.fin
  ·
    intro t
    have h_t := t.isLt
    conv_rhs at h_t =>
      simp
    unfold Tensor.T
    unfold Tensor.transpose
    simp
    rw [Permute.eq.Cast]
    have h_permute := EqPermute (0 : Fin 2) (s := [1, n])
    have := GetData.eq.GetDataGet.of.GtProd.GtLength_0.fin (i := t.val) (α := α) (s := (([1, n].permute (0 : Fin 2) 0).permute (1 : Fin 2) (-1)))
    simp at this
    erw [this]
    ·
      have h_tail_permute := TailPermute__Neg.eq.EraseIdx (d := ⟨1, by grind⟩) (s := ([1, n].permute (0 : Fin 2) 0))
      simp at h_tail_permute
      have h_t : t % (([1, n].permute (0 : Fin 2) 0).permute (1 : Fin 2) (-1)).tail.prod = 0 := by
        erw [h_tail_permute]
        simp [h_permute]
        omega
      simp only [h_t]
      have h_1 : ↑t / (([1, n].permute (0 : Fin 2) 0).permute (1 : Fin 2) (-1)).tail.prod = t := by
        erw [h_tail_permute]
        simp [h_permute]
      simp [h_1]
      have := Permute__Neg.eq.Cast_PermuteTail.of.Val.eq.SubLength_1 (by simp) (⟨v⟩ : Tensor α [1, n]) (i := ⟨1, by simp⟩) (d := 1)
      simp at this
      erw [this]
      have := GetPermuteTail.eq.Cast_Select.of.GtGet.GtLength_0 (by grind) (by simp; grind) (⟨v⟩ : Tensor α [1, n]) (k := t)
      simp at this
      erw [this]
      erw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
      erw [Vector.Get_0.eq.Head.fin]
      erw [Head.eq.Get_0.fin]
      erw [GetCast.eq.Get.of.Eq.fin]
      ·
        simp
        have h_t : 0 < (⟨t, 1 * (n * 1), n⟩ : Slice).length (1 * (n * 1)) * 1 := by
          simp
          rw [LengthSlice.eq.One.of.Lt (by assumption)]
          simp
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        fin_cases r
        erw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
        simp at h_qr
        symm at h_qr
        erw [GetGetSlice.eq.Get.of.Eq.Eq.Eq.Eq.fin (by simp) (by simp) (by simp) (by simp) (j := ⟨t, by simpa⟩)]
        erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
        simp [h_qr]
      ·
        simp
        rwa [LengthSlice.eq.One.of.Lt]
    ·
      erw [List.length_permute]
      grind
    ·
      erw [ProdPermute.eq.Prod]
      grind
  ·
    simp

@[path]
private lemma ndarray_row
-- given
  (v : Fin [1, n].prod → α) :
-- imply
  Function.SEq ((⟨v⟩ : NDArray α [1, n]).T.data) v := by
-- proof
  let X : NDArray α [1, n] := ⟨v⟩
  let XT : NDArray α [n, 1] := X.T
  change Function.SEq XT.data v
  let s0 : List ℕ := [1, n].permute (0 : Fin 2) 0
  have hs0 : s0 = [1, n] := EqPermute (0 : Fin 2) (s := [1, n])
  have hlen0 : s0.length = 2 := by simp [s0, List.length_permute]
  let i1 : Fin s0.length := ⟨1, by rw [hlen0]; decide⟩
  let Xc : NDArray α s0 := cast (congrArg (NDArray α) hs0) X
  let P1 : NDArray α (s0.permute i1 (-1)) := Xc.permute i1 (-1)
  have h_s0pos : s0.length > 0 := by rw [hlen0]; decide
  have hP1shape : s0.permute i1 (-1) = [n, 1] := by
    have h1 := Permute__Neg1.eq.Swap.of.GtVal_0 (s := s0) (i := i1) (by simp [i1])
    rw [h1]
    simp [hs0, i1]
  have hY1 : XT ≃ P1 := by
    show X.T ≃ P1
    unfold NDArray.T
    simp
    unfold NDArray.transpose
    exact SEqCast.of.SEq.Eq (h := hP1shape) (SEq.rfl P1)
  have h_pt : P1 ≃ Xc.permuteTail 2 :=
    Permute__Neg.as.PermuteTail.of.Val.eq.SubLength_1.ndarray
      (s := s0) (i := i1) (by simp [i1, hlen0]) Xc 1
  have h_pt0 : P1 ≃ Xc.permuteTail s0.length := by
    rwa [← hlen0] at h_pt
  have hTailLen : (Xc.permuteTail s0.length).length = s0[s0.length - 1] :=
    LengthPermuteTail.eq.Get.of.GtLength_0.ndarray h_s0pos Xc
  have h_nshape : ([n, 1] : List ℕ).prod = ([1, n] : List ℕ).prod := by simp
  apply SEq.of.All_EqGetS.Eq.fun h_nshape
  intro t
  simp only [GetElem.fin]
  have htn : t.val < n := by simpa [List.prod] using t.isLt
  have h_kt : t.val < s0[s0.length - 1] := by
    have hsl : s0[s0.length - 1] = n := by simp [hs0]
    rwa [hsl]
  have h_get := GetData.eq.GetDataGet.of.GtProd.GtLength_0.ndarray
    (i := t.val) (s := [n, 1]) (by simp) t.isLt XT
  have ht_eq : (⟨t.val, t.isLt⟩ : Fin ([n, 1] : List ℕ).prod) = t := Fin.ext rfl
  rw [← ht_eq]
  rw [h_get]
  have htailprod : ([n, 1] : List ℕ).tail.prod = 1 := by simp
  have hdiv : t.val / 1 = t.val := Nat.div_one _
  have hmod : t.val % 1 = 0 := Nat.mod_one _
  simp only [htailprod, hdiv, hmod]
  have hP1t : P1.length > t.val := by
    have e1 := Length.of.SEq.ndarray h_pt0
    rwa [e1, hTailLen]
  have hXTt : XT.length > t.val := by
    rwa [Length.of.SEq.ndarray hY1]
  have hTailT : (Xc.permuteTail s0.length).length > t.val := by
    rwa [hTailLen]
  have hrow1 : XT.get ⟨t.val, hXTt⟩ ≃ P1.get ⟨t.val, hP1t⟩ :=
    SEqGetS.of.SEq.GtLength.ndarray (h₀ := hXTt) hY1
  have hrow2 : P1.get ⟨t.val, hP1t⟩ ≃ (Xc.permuteTail s0.length).get ⟨t.val, hTailT⟩ :=
    SEqGetS.of.SEq.GtLength.ndarray (h₀ := hP1t) h_pt0
  have hSelT := GetPermuteTail.as.Select.of.GtGet.GtLength_0.ndarray
    (s := s0) (k := t.val) h_s0pos h_kt Xc
  have hrow := SEq.trans hrow1 (SEq.trans hrow2 hSelT)
  have ndCastData_apply : ∀ {S S' : List ℕ} (h : S = S') (Y : NDArray α S) (j : Fin S'.prod),
      (cast (congrArg (NDArray α) h) Y).data j =
        Y.data (Fin.cast (congrArg List.prod h).symm j) := by
    intro S S' h Y j
    subst h
    rfl
  have hrow_eq := SEq.cast.comm (V := fun s : List ℕ => NDArray α s) hrow
  rw [hrow_eq]
  let j0 : Fin ([n, 1] : List ℕ).tail.prod := ⟨0, by rw [htailprod]; decide⟩
  rw [ndCastData_apply hrow.left.symm (Xc.select ⟨s0.length - 1, by grind⟩ ⟨t.val, h_kt⟩) j0]
  have hsel := DataSelect.as.FlattenGetSliceSplitAtData.ndarray
    (X := Xc) (d := ⟨s0.length - 1, by grind⟩) (i := ⟨t.val, h_kt⟩)
  have hsel_eq := SEq.cast.comm (V := fun k => Fin k → α) hsel
  rw [hsel_eq]
  rw [GetCast.eq.Get.of.Eq.fun (h := hsel.left.symm)]
  let dLast : Fin s0.length := ⟨s0.length - 1, by grind⟩
  let depth : ℕ := dLast.val + 1
  let inn : ℕ := (s0.drop depth).prod
  let sl : Slice := ⟨(t.val : ℤ), ((s0.take depth).prod : ℤ), (s0[dLast] : ℤ)⟩
  let m : ℕ := sl.length (s0.take depth).prod
  let F : Fin m → Fin inn → α :=
    Function.getSliceFin (Function.splitAt Xc.data depth) sl
  have h_kd : t.val < s0[dLast] := by simpa [dLast] using h_kt
  have h1 := List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp dLast.isLt h_kd
  have h2 : (s0.eraseIdx dLast).prod = 1 := by
    simp [dLast, hs0, List.eraseIdx, List.prod_cons]
  have h_mi : m * inn = 1 := h1.trans h2
  let z : Fin (m * inn) := ⟨0, by rw [h_mi]; decide⟩
  change F.flatten z = v[Fin.cast h_nshape ⟨t.val, t.isLt⟩]
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul z.isLt
  have h_qr' : (z : ℕ) = ↑q * inn + ↑r := h_qr
  have hflat := GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q) (j := r) (h_t := h_qr') F
  simp only [GetElem.getElem] at hflat
  have hflat' : F.flatten z = F[q][r] := by simpa using hflat
  rw [hflat']
  show (Function.getSliceFin (Function.splitAt Xc.data (dLast.val + 1))
      (⟨(t.val : ℤ), ((s0.take (dLast.val + 1)).prod : ℤ), (s0[dLast] : ℤ)⟩ : Slice))[q][r] =
    v[Fin.cast h_nshape ⟨t.val, t.isLt⟩]
  have h_slice := GetGetSlice.eq.Get.of.GtGet.GtLength.fun
    (s := s0) (d := dLast.val) (j := t.val) dLast.isLt h_kd
    (v := Function.splitAt Xc.data (dLast.val + 1)) (i := q)
  simp only [GetElem.getElem] at h_slice
  simp only [GetElem.getElem]
  erw [h_slice]
  have split_lt : ∀ {S : List ℕ} {dd : ℕ} (ii : Fin (S.take dd).prod)
    (jj : Fin (S.drop dd).prod),
    ii.val * (S.drop dd).prod + jj.val < S.prod := by
    intro S dd ii jj
    rw [← List.prod_take_mul_prod_drop S dd]
    exact AddMul.lt.Mul ii jj
  have split_apply : ∀ {S : List ℕ} {dd : ℕ} (vv : Fin S.prod → α)
    (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
    Function.splitAt vv dd ii jj =
      vv ⟨ii.val * (S.drop dd).prod + jj.val, split_lt ii jj⟩ := by
    intro S dd vv ii jj
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun vv ii jj
  rw [split_apply]
  have peelData : ∀ {A B : List ℕ} (h : A = B) (Z : NDArray α B) (j : Fin A.prod),
      (cast (congrArg (NDArray α) h.symm) Z).data j =
        Z.data (Fin.cast (congrArg List.prod h) j) := by
    intro A B h Z j
    subst h
    rfl
  have peel : ∀ j : Fin s0.prod,
      Xc.data j = X.data (Fin.cast (congrArg List.prod hs0) j) :=
    fun j => peelData hs0 X j
  rw [peel]
  simp only [X]
  have hdrop1 : (s0.drop depth).prod = 1 := by simp [depth, dLast, hs0]
  have hinn1 : inn = 1 := hdrop1
  have hbase : (s0.take depth).prod = n := by simp [depth, dLast, hs0]
  have hstepN : s0[dLast] = n := by simp [dLast, hs0]
  have hm1 : m = 1 := by
    simp only [m, sl]
    rw [hbase, hstepN]
    exact LengthSlice.eq.One.of.Lt htn
  have hq0 : (q : ℕ) = 0 := by
    have hq : (q : ℕ) < m := q.isLt
    omega
  have hr0 : (r : ℕ) = 0 := by
    have hr : (r : ℕ) < inn := r.isLt
    omega
  apply congrArg v
  apply Fin.ext
  simp only [Fin.val_cast]
  simp only [hq0, hr0, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  have hdrop1' : (s0.drop (dLast.val + 1)).prod = 1 := hdrop1
  rw [hdrop1', Nat.mul_one]


-- created on 2026-04-23
-- updated on 2026-12-21
