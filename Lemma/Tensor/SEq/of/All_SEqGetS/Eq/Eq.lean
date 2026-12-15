import Lemma.Vector.SEq.of.EqLength_0.EqLength_0
import Lemma.Tensor.All_SEqDataSGet.of.All_SEqGetS.Eq
import Lemma.Tensor.Data.eq.FlattenMapRange
import Lemma.Vector.GetVal.eq.Get.of.Lt
import Lemma.Vector.GetFlatten_AddMul.eq.Get
import Lemma.Tensor.HEq.of.SEqDataS.Eq
import Lemma.Vector.SEq.of.Val
open Tensor Vector List Bool Nat Fin Set


@[path]
private lemma main
  {A : Tensor α (n :: s₀)}
  {B : Tensor α (m :: s₁)}
-- given
  (h₀ : n = m)
  (h₁ : s₀ = s₁)
  (h₂ : ∀ i : Fin n, A[i] ≃ B[(⟨i, by simp [← h₀]⟩ : Fin m)]) :
-- imply
  A ≃ B := by
-- proof
  if h_n : n = 0 then
    constructor
    ·
      rw [h_n]
      rw [h_n] at h₀
      rw [← h₀]
      simp
      assumption
    ·
      apply HEq.of.SEqDataS.Eq (by simp_all)
      apply SEq.of.EqLength_0.EqLength_0 <;>
      ·
        simp [List.Vector.length]
        simp_all
  else
    constructor
    ·
      rw [h₀]
      simp
      assumption
    ·
      have h₂ := All_SEqDataSGet.of.All_SEqGetS.Eq h₀ h₂
      have h_n := Gt_0.of.Ne_0 h_n
      apply HEq.of.SEqDataS.Eq (by simp_all)
      apply SEq.of.Val
      ext k x
      if h : k < A.data.val.length then
        simp_all
        apply Eq.is.Eq.Eq
        repeat rw [GetVal.eq.Get.of.Lt (by simp_all)]
        rw [← h₀, ← h₁] at h
        let ⟨q, r, h_eq⟩ := Any_Eq_AddMul.of.Lt_Mul h
        simp [Data.eq.FlattenMapRange, h_eq]
        let v_n : List.Vector (List.Vector α s₀.prod) n := (List.Vector.range n).map fun i ↦ A[i].data
        have h_a := GetFlatten_AddMul.eq.Get v_n
        simp at h_a
        have h_r : r.val < s₁.prod := by
          rw [← h₁]
          simp
        have h_q : q < m := by
          rw [← h₀]
          simp
        let v_m : List.Vector (List.Vector α s₁.prod) m := (List.Vector.range m).map fun i ↦ B[i].data
        have h_b := GetFlatten_AddMul.eq.Get v_m ⟨q, h_q⟩ ⟨r, h_r⟩
        simp [← h₁] at h_b
        simp [v_n] at h_a
        rw [h_a]
        simp [v_m] at h_b
        rw [h_b]
        simp [GetElem.getElem]
        simp [EqGetRange.fin]
        simp [List.Vector.get]
        repeat rw [GetVal.eq.Get.of.Lt (by grind)]
        apply Get.of.Eq.GtLength (show r < A[q].data.val.length by simp_all)
        exact Val.of.SEq (h₂ q)
      else
        apply Eq.is.Eq.Eq
        have h := Ge.of.NotLt h
        rw [GetElem.eq.None.of.LeLength h]
        simp_all

@[path]
private lemma ndarray
  {A : NDArray α (n :: s₀)}
  {B : NDArray α (m :: s₁)}
-- given
  (h₀ : n = m)
  (h₁ : s₀ = s₁)
  (h₂ : ∀ i : Fin n, A[i] ＝ B[(⟨i, by simp [← h₀]⟩ : Fin m)]) :
-- imply
  A ＝ B := by
-- proof
  change SEq _ _
  subst h₀
  subst h₁
  constructor
  · rfl
  ·
    apply HEq.of.SEqDataS.Eq.ndarray rfl
    change Function.SEq A.data B.data
    constructor
    · rfl
    ·
      apply heq_of_eq
      funext k
      have hrow : ∀ i : Fin n, Function.SEq A[i].data B[i].data :=
        All_SEqDataSGet.of.All_SEqGetS.Eq.ndarray rfl h₂
      if hp : s₀.prod = 0 then
        exact Fin.elim0 (Fin.cast (by simp [hp]) k)
      else
        have hp0 : 0 < s₀.prod := Nat.pos_of_ne_zero hp
        have hq : k.val / s₀.prod < n := by
          rw [Nat.div_lt_iff_lt_mul hp0]
          simpa [List.prod_cons, Nat.mul_comm] using k.isLt
        let q : Fin n := ⟨k.val / s₀.prod, hq⟩
        let r : Fin s₀.prod := ⟨k.val % s₀.prod, Nat.mod_lt _ hp0⟩
        have hkval : q.val * s₀.prod + r.val = k.val := by
          dsimp [q, r]
          rw [Nat.mul_comm]
          exact Nat.div_add_mod k.val s₀.prod
        have hbound : q.val * s₀.prod + r.val < (n :: s₀).prod := by
          simpa only [hkval] using k.isLt
        have hk : k = ⟨q.val * s₀.prod + r.val, hbound⟩ := by
          apply Fin.ext
          change k.val = k.val / s₀.prod * s₀.prod + k.val % s₀.prod
          rw [Nat.mul_comm]
          exact (Nat.div_add_mod k.val s₀.prod).symm
        rw [hk]
        exact congrFun (eq_of_heq (hrow q).right) r


-- created on 2025-05-23
-- updated on 2026-12-15
