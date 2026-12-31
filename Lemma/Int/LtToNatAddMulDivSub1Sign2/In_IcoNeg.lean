module
public import Lemma.Int.AddMulDivSub1Sign2.in.Ico0.In_IcoNeg
public import Lemma.Int.EqToNat.Ge_0
open Int
public section


@[path]
private lemma main
  {i : ℤ}
  {n : ℕ}
-- given
  (h : i ∈ Ico (-n : ℤ) n) :
-- imply
  (Slice.Add_Mul_DivSub1Sign_2 n i).toNat < n := by
-- proof
  have h := AddMulDivSub1Sign2.in.Ico0.In_IcoNeg h
  let ⟨h_le, h_lt⟩ := h
  have := EqToNat.Ge_0 h_le
  simp_all


-- created on 2025-06-26
-- updated on 2026-11-29
