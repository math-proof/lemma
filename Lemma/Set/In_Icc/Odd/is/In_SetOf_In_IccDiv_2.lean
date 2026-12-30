import Lemma.Nat.Odd.is.Any_Eq_AddMul2
import Lemma.Set.In_Icc.is.Le.et.Le
open Set Nat


/--
attribute generated:
- [path](?lemma=Set.In_Icc.Odd.is.In_SetOf_In_IccDiv_2)
- [comm](?lemma=Set.In_SetOf_In_IccDiv_2.is.In_Icc.Odd)
- [mp](?lemma=Set.In_SetOf_In_IccDiv_2.of.In_Icc.Odd)
- [mpr](?lemma=Set.In_Icc.Odd.of.In_SetOf_In_IccDiv_2)
-/
@[path, comm, mp, mpr]
private lemma main
  {a b n : ℤ} :
-- imply
  (n ∈ Icc a b ∧ n is odd) ↔
    n ∈ {2 * k + 1 | k ∈ Icc (a / 2) ((b - 1) / 2)} := by
-- proof
  constructor
  ·
    intro ⟨h₁, h⟩
    obtain ⟨k, hk⟩ := Any_Eq_AddMul2.of.Odd h
    rw [Set.mem_ofPred]
    refine ⟨k, ?_, hk.symm⟩
    obtain ⟨ha, hb⟩ := Le.et.Le.of.In_Icc h₁
    apply In_Icc.of.Le.et.Le
    ·
      rw [Int.ediv_le_iff_le_mul (by norm_num : (0 : ℤ) < 2)]
      grind
    ·
      rw [Int.le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 2)]
      grind
  ·
    intro h
    rw [Set.mem_ofPred] at h
    obtain ⟨k, hk_icc, hk_eq⟩ := h
    constructor
    ·
      rw [← hk_eq]
      obtain ⟨ha, hb⟩ := Le.et.Le.of.In_Icc hk_icc
      apply In_Icc.of.Le.et.Le
      ·
        rw [Int.ediv_le_iff_le_mul (by norm_num : (0 : ℤ) < 2)] at ha
        grind
      ·
        rw [Int.le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 2)] at hb
        grind
    ·
      exact Odd.of.Any_Eq_AddMul2 ⟨k, hk_eq.symm⟩


-- created on 2018-05-31
-- updated on 2026-12-30
