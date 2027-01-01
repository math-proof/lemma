module
public import Def.Data.List.Slice
public import Theorem.Data.Set.Sets
public import Lemma.Int.EqDivSub1Sign_20.Ge_0
public import Lemma.Int.EqDivSub_Sign_21.Lt_0
open Int


@[path]
private lemma main
  {i : ℤ}
  {n : ℕ}
-- given
  (h : i ∈ Ico (-n : ℤ) n) :
-- imply
  Slice.Add_Mul_DivSub1Sign_2 n i ∈ Ico (0 : ℤ) n := by
-- proof
  obtain ⟨h₀, h₁⟩ := h
  unfold Slice.Add_Mul_DivSub1Sign_2
  if hi : i ≥ 0 then
    rw [EqDivSub1Sign_20.Ge_0 hi, mul_zero, add_zero]
    exact ⟨hi, h₁⟩
  else
    rw [EqDivSub_Sign_21.Lt_0 (by omega), mul_one]
    constructor <;> omega


-- created on 2025-06-26
-- updated on 2027-01-01
