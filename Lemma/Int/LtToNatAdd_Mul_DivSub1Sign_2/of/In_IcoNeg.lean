module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.List.Slice
public import Lemma.Int.InAdd_Mul_DivSub1Sign_2.of.In_IcoNeg
public import Lemma.Int.EqToNat.of.Ge_0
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
  have h := InAdd_Mul_DivSub1Sign_2.of.In_IcoNeg h
  let ⟨h_le, h_lt⟩ := h
  have := EqToNat.of.Ge_0 h_le
  simp_all


-- created on 2025-06-26
-- updated on 2026-11-29
