import Lemma.Tensor.Data.eq.FlattenMapRange_GetToVector
import Lemma.Tensor.DataGetToVector.as.ArraySliceData
import Lemma.Vector.EqFlattenMapRange.of.All_SEqArraySlice
open Tensor Vector


@[path]
private lemma main
  {a b : Tensor α (s₀ :: s)}
-- given
  (h : ∀ i : Fin s₀, a.toVector[i].data = b.toVector[i].data) :
-- imply
  a = b := by
-- proof
  apply Eq.of.EqDataS
  rw [Data.eq.FlattenMapRange_GetToVector b]
  let data : List.Vector α (s₀ * s.prod) := a.data
  have h_data : data = a.data := rfl
  rw [← h_data]
  apply Eq_FlattenMapRange.of.All_SEqArraySlice
  rw [h_data]
  intro i
  apply (ArraySliceData.as.DataGetToVector a i).trans
  rw [h i]
  rfl

@[path]
private lemma ndarray
  {a b : NDArray α (s₀ :: s)}
-- given
  (h : ∀ i : Fin s₀, (a.toVector i).data = (b.toVector i).data) :
-- imply
  a = b := by
-- proof
  apply congrArg NDArray.mk
  funext k
  have hp : s.prod = 0 ∨ s.prod > 0 := Nat.eq_zero_or_pos s.prod
  obtain hp | hp := hp
  ·
    have hk : k.val < 0 := by simpa [List.prod_cons, hp] using k.isLt
    omega
  ·
    have hi_lt : k.val / s.prod < s₀ := by
      have hk := k.isLt
      simp only [List.prod_cons] at hk
      exact (Nat.div_lt_iff_lt_mul hp).mpr hk
    let i : Fin s₀ := ⟨k.val / s.prod, hi_lt⟩
    let j : Fin s.prod := ⟨k.val % s.prod, Nat.mod_lt _ hp⟩
    have hk : k.val = i.val * s.prod + j.val := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod k.val s.prod).symm
    have hk_lt : i.val * s.prod + j.val < (s₀ :: s).prod := hk ▸ k.isLt
    have hkfin : k = ⟨i.val * s.prod + j.val, hk_lt⟩ := Fin.ext hk
    have hrow := congrFun (h i) j
    simpa only [NDArray.toVector, hkfin] using hrow


-- created on 2025-05-18
-- updated on 2026-12-14
