import Lemma.Tensor.Div_KeepdimSum.eq.Div_Sum
import Lemma.Tensor.Ge_0.is.All_Le0GetData
import Lemma.Tensor.ExpAdd_MulInfty.eq.Mul_Stack_Bool.rect
import Lemma.Tensor.GeExp_0
import Lemma.Tensor.GetKeepdim.eq.KeepdimCast_Get.of.GtGet_0.Gt_0.GtLength
import Lemma.Tensor.GetSoftmax.eq.SoftmaxGet.of.GtGet_0.LtAdd_1Length
import Lemma.Tensor.GetSum.as.SumGet.of.GtGet_0.LtAdd_1Length
import Lemma.Tensor.Le0Get.of.Ge_0
import Lemma.Tensor.Le0Mul.of.Ge_0.Ge_0
import Lemma.Tensor.Le0Stack.of.All_Ge_0
import Lemma.Tensor.Softmax.eq.DivExp_KeepdimSumExp
import Lemma.Tensor.XEqDivS_Sum_0.of.XEq.NotInfinitesimalSum.Ge_0
import Lemma.Hyperreal.OfRealExp.eq.ExpOfReal
import Lemma.Tensor.DataAdd.eq.AddDataS
import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Tensor.DataSub.eq.SubDataS
import Lemma.Tensor.Eq.is.EqDataS
open Tensor Hyperreal
set_option maxHeartbeats 800000


private lemma ge_zero_mask
  {n m : ℕ}
-- given
  (p : Fin n → Fin m → Bool) :
-- imply
  let Ξ : Tensor ℝ* [n, m] := [i < n] [j < m] ((p i j : Bool).toNat)
  Ξ ≥ 0 := by
-- proof
  intro Ξ
  apply Le0Stack.of.All_Ge_0 (X := fun i : Fin n => [j < m] ((p i j : Bool).toNat : Tensor ℝ* []))
  intro i'
  apply Le0Stack.of.All_Ge_0 (X := fun j : Fin m => ((p i' j : Bool).toNat : Tensor ℝ* []))
  intro j'
  refine ge_iff_le.mpr ?_
  apply Le.of.LeDataS
  intro k
  have hzero : ((0 : Tensor ℝ* []).data)[k] = (0 : ℝ*) := by
    rw [EqData0'0]
    apply Vector.EqGet0_0.fin (α := ℝ*) k
  fin_cases k
  rw [hzero]
  change (0 : ℝ*) ≤ ((p i' j' : Bool).toNat : Tensor ℝ* []).data[0]
  cases p i' j'
  ·
    change (0 : ℝ*) ≤ ((0 : ℕ) : ℝ*)
    apply Nat.cast_nonneg 0
  ·
    change (0 : ℝ*) ≤ ((1 : ℕ) : ℝ*)
    apply Nat.cast_nonneg 1

private lemma ndarray_ge_zero_mask
  {n m : ℕ}
-- given
  (p : Fin n → Fin m → Bool) :
-- imply
  let Ξ : NDArray ℝ* [n, m] := [i : n] [j : m] ((p i j : Bool).toNat)
  Ξ ≥ 0 := by
-- proof
  intro Ξ
  apply Le0Stack.of.All_Ge_0.ndarray (X := fun i : Fin n => [j : m] ((p i j : Bool).toNat : NDArray ℝ* []))
  intro i'
  apply Le0Stack.of.All_Ge_0.ndarray (X := fun j : Fin m => ((p i' j : Bool).toNat : NDArray ℝ* []))
  intro j'
  refine ge_iff_le.mpr ?_
  apply Le.of.LeDataS.ndarray
  intro k
  fin_cases k
  change (0 : ℝ*) ≤ ((p i' j' : Bool).toNat : NDArray ℝ* []).data ⟨0, by simp⟩
  cases p i' j'
  ·
    change (0 : ℝ*) ≤ ((0 : ℕ) : ℝ*)
    apply Nat.cast_nonneg 0
  ·
    change (0 : ℝ*) ≤ ((1 : ℕ) : ℝ*)
    apply Nat.cast_nonneg 1

private lemma not_infinitesimal_sum
  {m : ℕ}
  {x : List.Vector ℝ* m}
  {j : Fin m}
  {δ : ℝ}
-- given
  (h_x : ∀ k : Fin m, (0 : ℝ*) ≤ x[k])
  (h_δ : δ > 0)
  (h_j : Hyperreal.ofReal δ ≤ x[j]) :
-- imply
  ¬(x.sum → 0) := by
-- proof
  intro h
  rw [Infinitesimal.is.All_LtAbs] at h
  have h1 := h ⟨δ, h_δ⟩
  have h2 : x[j] ≤ x.sum := by
    rw [Vector.Sum.eq.Sum_Get]
    exact Finset.single_le_sum (f := fun k : Fin m => x[k]) (fun k _ => h_x k) (Finset.mem_univ j)
  have h3 : (0 : ℝ*) ≤ x.sum := le_trans (h_x j) h2
  rw [abs_of_nonneg h3] at h1
  have : Hyperreal.ofReal δ ≤ x.sum := le_trans h_j h2
  apply absurd h1 (not_lt.mpr this)

private lemma ndarray_not_infinitesimal_sum
  {m : ℕ}
  {x : Fin m → ℝ*}
  {j : Fin m}
  {δ : ℝ}
-- given
  (h_x : ∀ k : Fin m, (0 : ℝ*) ≤ x[k])
  (h_δ : δ > 0)
  (h_j : Hyperreal.ofReal δ ≤ x[j]) :
-- imply
  ¬(x.sum → 0) := by
-- proof
  intro h
  rw [Infinitesimal.is.All_LtAbs] at h
  have h1 := h ⟨δ, h_δ⟩
  have h2 : x[j] ≤ x.sum := by
    unfold Function.sum
    rw [finsum_eq_sum_of_fintype]
    exact Finset.single_le_sum (f := fun k : Fin m => x[k]) (fun k _ => h_x k) (Finset.mem_univ j)
  have h3 : (0 : ℝ*) ≤ x.sum := le_trans (h_x j) h2
  rw [abs_of_nonneg h3] at h1
  have : Hyperreal.ofReal δ ≤ x.sum := le_trans h_j h2
  apply absurd h1 (not_lt.mpr this)

private lemma lower_bound
  {n m : ℕ}
  {p : Fin n → Fin m → Bool}
  {i : Fin n}
  {j : Fin m}
-- given
  (h_i : (i : ℕ) < n)
  (h_jd : p i j = true)
  (A : Tensor ℝ [n, m]) :
-- imply
  let Ξ : Tensor ℝ* [n, m] := [i < n] [j < m] ((p i j : Bool).toNat)
  let A' : Tensor ℝ* [n, m] := A
  Hyperreal.ofReal (Real.exp ((A[i] : Tensor ℝ [m]).data.get (Fin.cast (by simp) j))) ≤
    (((Exp.exp A').get ⟨i, h_i⟩ * Ξ.get ⟨i, h_i⟩ : Tensor ℝ* [m]).data.get (Fin.cast (by simp) j)) := by
-- proof
  intro Ξ A'
  have hexp : (Exp.exp A').get ⟨i, h_i⟩ = Exp.exp (A'.get ⟨i, h_i⟩) := GetExp.eq.ExpGet.fin (X := A') ⟨i, h_i⟩
  have h2 : (A'.get ⟨i, h_i⟩ : Tensor ℝ* [m]) = (A[i] : Tensor ℝ [m]).map Hyperreal.ofReal := by
    simp [GetElem.getElem, A']
    erw [GetMap.eq.MapGet.fin]
    rfl
  have hmul := Vector.GetMul.eq.MulGetS.fin ((Exp.exp A').get ⟨i, h_i⟩).data (Ξ.get ⟨i, h_i⟩).data (Fin.cast (by simp) j)
  have e1 : ((Exp.exp A').get ⟨i, h_i⟩).data.get (Fin.cast (by simp) j) = Hyperreal.ofReal (Real.exp ((A[i] : Tensor ℝ [m]).data.get (Fin.cast (by simp) j))) := by
    rw [hexp, h2]
    erw [DataExp.eq.ExpData]
    erw [Vector.GetExp.eq.ExpGet.fin]
    simp only [Tensor.map, GetElem.getElem, List.Vector.get_map]
    exact (ExpOfReal.eq.OfRealExp _)
  have e2 : (Ξ.get ⟨i, h_i⟩).data.get (Fin.cast (by simp) j) = 1 := by
    have := GetData.eq.GetDataGet.of.Lt.fin (α := ℝ*) (n := m) (i := j) j.isLt (Ξ.get ⟨i, h_i⟩)
    simp at this
    refine this.trans ?_
    have hb : p i j = true := h_jd
    have hrow : (Ξ.get ⟨i, h_i⟩ : Tensor ℝ* [m]) = [j < m] ((p i j : Bool).toNat) := by
      exact EqGetStack.fin (fun i : Fin n => [j < m] ((p i j : Bool).toNat : Tensor ℝ* [])) i
    rw [hrow]
    erw [EqGetStack.fin (fun j : Fin m => ((p i j : Bool).toNat : Tensor ℝ* [])) j]
    refine (show ∀ (b : Bool) (_ : b = true), ((b.toNat : ℕ) : Tensor ℝ* []).data[0] = 1 from ?_) _ hb
    intro b hb'
    subst hb'
    change ((1 : ℕ) : Tensor ℝ* []).data[0] = 1
    refine ((Vector.Get_0.eq.Head.fin _).trans (EqHeadData.nat (α := ℝ*) 1)).trans ?_
    apply Nat.cast_one
  show _ ≤ (((Exp.exp A').get ⟨i, h_i⟩).data * (Ξ.get ⟨i, h_i⟩).data).get (Fin.cast (by simp) j)
  rw [hmul, e1, e2]
  simp

private lemma ndarray_lower_bound
  {n m : ℕ}
  {p : Fin n → Fin m → Bool}
  {i : Fin n}
  {j : Fin m}
-- given
  (h_i : (i : ℕ) < n)
  (h_jd : p i j = true)
  (A : NDArray ℝ [n, m]) :
-- imply
  let Ξ : NDArray ℝ* [n, m] := [i : n] [j : m] ((p i j : Bool).toNat)
  let A' : NDArray ℝ* [n, m] := A
  Hyperreal.ofReal (Real.exp A[i].data[j]) ≤
    ((Exp.exp A').get ⟨i, h_i⟩ * Ξ.get ⟨i, h_i⟩ : NDArray ℝ* [m]).data[j] := by
-- proof
  intro Ξ A'
  have hb : p i j = true := h_jd
  change Hyperreal.ofReal (Real.exp A[i].data[j]) ≤
    ((Exp.exp A').get ⟨i, h_i⟩).data[j] * (Ξ.get ⟨i, h_i⟩).data[j]
  have hrow : (Ξ.get ⟨i, h_i⟩ : NDArray ℝ* [m]) =
      [j' : m] ((p i j' : Bool).toNat : NDArray ℝ* []) := by
    change (Ξ[i]'(by change i.val < n; exact h_i) : NDArray ℝ* [m]) = _
    simpa [Ξ] using (EqGetStack.ndarray (f := fun i' : Fin n =>
      [j' : m] ((p i' j' : Bool).toNat : NDArray ℝ* [])) ⟨i, h_i⟩)
  have hΞ : (Ξ.get ⟨i, h_i⟩).data[j] = (1 : ℝ*) := by
    rw [hrow]
    have hcell := EqGetStack.ndarray (f := fun j' : Fin m =>
      ((p i j' : Bool).toNat : NDArray ℝ* [])) j
    have hcell' : (([j' : m] ((p i j' : Bool).toNat : NDArray ℝ* [])).get j).data
      ⟨0, by simp⟩ = (1 : ℝ*) := by
      have h := congrArg (fun Z : NDArray ℝ* [] => Z.data ⟨0, by simp⟩) hcell
      change (([j' : m] ((p i j' : Bool).toNat : NDArray ℝ* [])).get j).data
        ⟨0, by simp⟩ = ((p i j : Bool).toNat : ℝ*) at h
      rw [hb] at h
      simpa using h
    rw [← hcell']
    apply congrArg (fun idx : Fin [m].prod =>
      ([j' : m] ((p i j' : Bool).toNat : NDArray ℝ* [])).data idx)
    apply Fin.ext
    simp
  have hA : ((Exp.exp A').get ⟨i, h_i⟩).data[j] =
      Hyperreal.ofReal (Real.exp A[i].data[j]) := by
    simp [A', NDArray.get, NDArray.toVector, NDArray.map, Exp.exp, List.prod_cons]
    change Hyperreal.ofReal (Real.exp (A.data ⟨i.val * m + j.val, _⟩)) = _
    apply congrArg Hyperreal.ofReal
    congr 1
    change A.data ⟨i.val * m + j.val, _⟩ =
      (A.get ⟨i.val, by simp [NDArray.length]⟩).data ⟨j.val, by simp [List.prod_cons]⟩
    apply congrArg A.data
    apply Fin.ext
    simp [List.prod_cons]
  rw [hA, hΞ, mul_one]

/--
Generic hyperreal masked softmax (py: `softmax(A + (Ξ - 1) * oo)` for a 0/1 mask `Ξ`), row by row:
\[
\operatorname{softmax}\left(A + (\Xi - 1) \cdot \infty\right) \approx
\left[ \frac{e^{A_i} \cdot \Xi_i}{\sum_j e^{A_{ij}} \Xi_{ij}} \right]_{i < n},
\qquad \Xi_{ij} = [p_{ij}].
\]
The only hypothesis is `h_ne` (every row has an unmasked entry), needed for the denominator to be non-infinitesimal.
-/
@[path]
private lemma main
  {n m : ℕ}
  {p : Fin n → Fin m → Bool}
-- given
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, p i j = true)
  (A : Tensor ℝ [n, m]) :
-- imply
  let Ξ : Tensor ℝ* [n, m] := [i < n] [j < m] ((p i j : Bool).toNat)
  let A : Tensor ℝ* [n, m] := A
  (A + (Ξ - 1) * ∞).softmax ≈ [i < n] Exp.exp A[i] * Ξ[i] / id (α := Tensor ℝ* []) ((Exp.exp A[i] * Ξ[i]).sum 0) := by
-- proof
  intro Ξ A'
  have hbridge : A' + (Ξ - 1) * ∞ = A' - (1 - Ξ) * ∞ := by
    apply Eq.of.EqDataS
    simp only [DataSub.eq.SubDataS, DataAdd.eq.AddDataS, DataMul.eq.MulData]
    ext i
    simp only [Vector.GetSub.eq.SubGetS.fin, Vector.GetAdd.eq.AddGetS.fin, Vector.GetMul.eq.MulGet.fin]
    ring
  have h_Ξ : Exp.exp (A' + (Ξ - 1) * ∞) ≈ Exp.exp A' * Ξ := by
    rw [hbridge]
    exact ExpAdd_MulInfty.eq.Mul_Stack_Bool.rect p A
  generalize A' + (Ξ - 1) * ∞ = a' at h_Ξ ⊢
  apply @Tensor.XEq.of.All_XEqGetS.fin
  intro i
  have hi : (i : ℕ) < n := i.isLt
  have h_Ξᵢ := (Tensor.All_XEqGetS.of.XEq.fin h_Ξ) i
  rw [Tensor.GetMul.eq.MulGetS.fin] at h_Ξᵢ
  have hΞ0 : Ξ ≥ 0 := ge_zero_mask p
  have hexp : (Exp.exp A').get ⟨i, hi⟩ = Exp.exp (A'.get ⟨i, hi⟩) :=
    GetExp.eq.ExpGet.fin (X := A') ⟨i, hi⟩
  have h_pos : (Exp.exp A').get ⟨i, hi⟩ * Ξ.get ⟨i, hi⟩ ≥ 0 := by
    apply Le0Mul.of.Ge_0.Ge_0
    ·
      rw [hexp]
      exact GeExp_0 _
    ·
      exact Le0Get.of.Ge_0 hΞ0 ⟨i, hi⟩
  have h_not : ¬(((Exp.exp A').get ⟨i, hi⟩ * Ξ.get ⟨i, hi⟩ : Tensor ℝ* [m]).data.sum → 0) := by
    obtain ⟨j, hj⟩ := h_ne i
    apply not_infinitesimal_sum
      (j := Fin.cast (by simp) j)
      (δ := Real.exp ((A[i] : Tensor ℝ [m]).data.get (Fin.cast (by simp) j)))
      (fun k => All_Le0GetData.of.Ge_0 h_pos k)
      (Real.exp_pos _)
      (lower_bound hi hj A)
  have h_fin := XEqDivS_Sum_0.of.XEq.NotInfinitesimalSum.Ge_0 h_pos h_not (y := (Exp.exp a').get ⟨i, hi⟩) h_Ξᵢ
  rw [GetExp.eq.ExpGet.fin (X := a') i, hexp] at h_fin
  have h_left : a'.softmax.get i = (a'.get ⟨i, hi⟩).softmax 0 :=
    GetSoftmax.eq.SoftmaxGet.of.GtGet_0.LtAdd_1Length (d := 0) (i := i) (by simp) hi a'
  rw [h_left, Softmax.eq.DivExp_KeepdimSumExp]
  erw [Div_KeepdimSum.eq.Div_Sum]
  have h_right := EqGetStack.fin (fun j : Fin n =>
    Exp.exp A'[j] * Ξ[j] / id (α := Tensor ℝ* []) ((Exp.exp A'[j] * Ξ[j]).sum 0)) i
  erw [h_right]
  exact h_fin

@[path]
private lemma ndarray
  {n m : ℕ}
  {p : Fin n → Fin m → Bool}
-- given
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, p i j = true)
  (A : NDArray ℝ [n, m]) :
-- imply
  let Ξ : NDArray ℝ* [n, m] := [i : n] [j : m] ((p i j : Bool).toNat)
  let A : NDArray ℝ* [n, m] := A
  (A + (Ξ - 1) * ∞).softmax ≈ [i : n] Exp.exp A[i] * Ξ[i] / id (α := NDArray ℝ* []) ((Exp.exp A[i] * Ξ[i]).sum 0) := by
-- proof
  intro Ξ A'
  have hbridge : A' + (Ξ - 1) * ∞ = A' - (1 - Ξ) * ∞ := by
    apply congrArg NDArray.mk
    funext i
    show A'.data i + (Ξ.data i - (1 : NDArray ℝ* [n, m]).data i) * ∞ =
      A'.data i - ((1 : NDArray ℝ* [n, m]).data i - Ξ.data i) * ∞
    have h1 : (1 : NDArray ℝ* [n, m]).data i = (1 : ℝ*) := rfl
    rw [h1]
    ring
  have h_Ξ : Exp.exp (A' + (Ξ - 1) * ∞) ≈ Exp.exp A' * Ξ := by
    rw [hbridge]
    exact ExpAdd_MulInfty.eq.Mul_Stack_Bool.rect.ndarray p A
  generalize A' + (Ξ - 1) * ∞ = a' at h_Ξ ⊢
  apply (XEq.is.All_XEqGetS.of.GtLength_0.ndarray (s := [n, m]) (by simp)
    a'.softmax ([i : n] Exp.exp A'[i] * Ξ[i] / id (α := NDArray ℝ* []) ((Exp.exp A'[i] * Ξ[i]).sum 0))).mpr
  intro i
  have hi : (i : ℕ) < n := i.isLt
  have h_Ξᵢ := (XEq.is.All_XEqGetS.of.GtLength_0.ndarray (s := [n, m]) (by simp)
    (Exp.exp a') (Exp.exp A' * Ξ)).mp h_Ξ i
  change (Exp.exp a').get ⟨i, hi⟩ ≈ ((Exp.exp A').get ⟨i, hi⟩ * Ξ.get ⟨i, hi⟩ : NDArray ℝ* [m]) at h_Ξᵢ
  have hΞ0 : Ξ ≥ 0 := ndarray_ge_zero_mask p
  have hexp : (Exp.exp A').get ⟨i, hi⟩ = Exp.exp (A'.get ⟨i, hi⟩) := rfl
  have h_pos : ((Exp.exp A').get ⟨i, hi⟩ * Ξ.get ⟨i, hi⟩ : NDArray ℝ* [m]) ≥ 0 := by
    apply Le0Mul.of.Ge_0.Ge_0.ndarray
    ·
      rw [hexp]
      exact GeExp_0.ndarray _
    ·
      exact Le0Get.of.Ge_0.ndarray hΞ0 ⟨i, hi⟩
  have h_not : ¬(((Exp.exp A').get ⟨i, hi⟩ * Ξ.get ⟨i, hi⟩ : NDArray ℝ* [m]).data.sum → 0) := by
    obtain ⟨j, hj⟩ := h_ne i
    apply ndarray_not_infinitesimal_sum
      (j := ⟨j.val, (by simp [List.prod_cons])⟩)
      (δ := Real.exp A[i].data[j])
      (fun k => All_Le0GetData.of.Ge_0.ndarray h_pos k)
      (Real.exp_pos _)
      (show Hyperreal.ofReal (Real.exp A[i].data[j]) ≤
        ((Exp.exp A').get ⟨i, hi⟩ * Ξ.get ⟨i, hi⟩ : NDArray ℝ* [m]).data
          ⟨j.val, (by simp [List.prod_cons])⟩ by
        change Hyperreal.ofReal (Real.exp A[i].data[j]) ≤
          ((Exp.exp A').get ⟨i, hi⟩ * Ξ.get ⟨i, hi⟩ : NDArray ℝ* [m]).data[j]
        exact ndarray_lower_bound hi hj A)
  have h_fin := XEqDivS_Sum_0.of.XEq.NotInfinitesimalSum.Ge_0.ndarray
    (x := ((Exp.exp A').get ⟨i, hi⟩ * Ξ.get ⟨i, hi⟩ : NDArray ℝ* [m]))
    (y := ((Exp.exp a').get ⟨i, hi⟩ : NDArray ℝ* [m]))
    h_pos h_not h_Ξᵢ
  have h_left : (a'.softmax 1).get ⟨i, hi⟩ =
      ((Exp.exp a').get ⟨i, hi⟩ : NDArray ℝ* [m]) / (((Exp.exp a').get ⟨i, hi⟩ : NDArray ℝ* [m]).sum 0).keepdim := by
    have hden : ((Exp.exp a').sum 1).keepdim.get ⟨i, hi⟩ =
        ((Exp.exp (a'.get ⟨i, hi⟩)).sum 0).keepdim := by
      have hk := GetKeepdim.eq.KeepdimCast_Get.of.GtGet_0.Gt_0.GtLength.ndarray
        (s := [n, m]) (d := 1) (i := i.val) (by simp) (by omega) (by simp) ((Exp.exp a').sum 1)
      have hs := GetSum.as.SumGet.of.GtGet_0.LtAdd_1Length.ndarray
        (s := [n, m]) (d := 0) (i := i.val) (by simp) (by simp) (Exp.exp a')
      have hexp_a : (Exp.exp a').get ⟨i.val, by simp [NDArray.length]⟩ =
          Exp.exp (a'.get ⟨i, hi⟩) := rfl
      have hsum : ((Exp.exp a').sum 1).get ⟨i.val, by simp [NDArray.length]⟩ =
          (Exp.exp (a'.get ⟨i, hi⟩)).sum 0 := by
        have hs' : HEq (((Exp.exp a').sum 1).get ⟨i.val, by simp [NDArray.length]⟩)
          (((Exp.exp a').get ⟨i.val, by simp [NDArray.length]⟩).sum 0) := hs.2
        rw [eq_of_heq hs', hexp_a]
      rw [hk, hsum]
      rfl
    rw [Softmax.eq.DivExp_KeepdimSumExp.ndarray (X := a') 1]
    apply congrArg NDArray.mk
    funext k
    have hkpos : 0 < m := by
      simpa [List.prod_cons] using (Nat.lt_of_le_of_lt (Nat.zero_le k.val) (by simpa [List.prod_cons] using k.isLt))
    have hklt : k.val < m := by simpa [List.prod_cons] using k.isLt
    have hb : i.val * m + k.val < n * m := by nlinarith [i.isLt, hklt, hkpos]
    change (Exp.exp a').data ⟨i.val * [m].prod + k.val, by simp [List.prod_cons, hb]⟩ / ((Exp.exp a').sum 1).keepdim.data ⟨i.val * [m].prod + k.val, by simp [List.prod_cons, hb]⟩ =
      (Exp.exp (a'.get ⟨i, hi⟩)).data ⟨k.val, by simpa [List.prod_cons] using k.isLt⟩ / ((Exp.exp (a'.get ⟨i, hi⟩)).sum 0).keepdim.data ⟨k.val, by simpa [List.prod_cons] using k.isLt⟩
    have hnum : (Exp.exp a').data ⟨i.val * [m].prod + k.val, by simp [List.prod_cons, hb]⟩ =
        (Exp.exp (a'.get ⟨i, hi⟩)).data ⟨k.val, by simpa [List.prod_cons] using k.isLt⟩ := by
      rfl
    have hden_data : ((Exp.exp a').sum 1).keepdim.data ⟨i.val * [m].prod + k.val, by simp [List.prod_cons, hb]⟩ =
        ((Exp.exp (a'.get ⟨i, hi⟩)).sum 0).keepdim.data ⟨k.val, by simpa [List.prod_cons] using k.isLt⟩ := by
      change (((Exp.exp a').sum 1).keepdim.get ⟨i, hi⟩).data ⟨k.val, by simpa [List.prod_cons] using k.isLt⟩ = _
      rw [hden]
    rw [hnum, hden_data]
  have h_right :
    (([i' : n] Exp.exp A'[i'] * Ξ[i'] / id (α := NDArray ℝ* []) ((Exp.exp A'[i'] * Ξ[i']).sum 0))).get ⟨i, hi⟩ =
      Exp.exp A'[i] * Ξ[i] / id (α := NDArray ℝ* []) ((Exp.exp A'[i] * Ξ[i]).sum 0) := by
    simpa [GetElem.getElem] using (EqGetStack.ndarray (fun j' : Fin n =>
      Exp.exp A'[j'] * Ξ[j'] / id (α := NDArray ℝ* []) ((Exp.exp A'[j'] * Ξ[j']).sum 0)) i)
  change (a'.softmax 1).get ⟨i, hi⟩ ≈
    (([i' : n] Exp.exp A'[i'] * Ξ[i'] / id (α := NDArray ℝ* []) ((Exp.exp A'[i'] * Ξ[i']).sum 0)).get ⟨i, hi⟩)
  rw [h_left, h_right]
  have h_div : ((Exp.exp a').get ⟨i, hi⟩ : NDArray ℝ* [m]) / (((Exp.exp a').get ⟨i, hi⟩ : NDArray ℝ* [m]).sum 0).keepdim =
      ((Exp.exp a').get ⟨i, hi⟩ : NDArray ℝ* [m]) / (show NDArray ℝ* [] from (((Exp.exp a').get ⟨i, hi⟩ : NDArray ℝ* [m]).sum 0)) := by
    exact Div_KeepdimSum.eq.Div_Sum.ndarray ((Exp.exp a').get ⟨i, hi⟩ : NDArray ℝ* [m])
  rwa [h_div]


-- created on 2026-10-01
-- updated on 2027-01-01
