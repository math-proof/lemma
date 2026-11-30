module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.List.Slice
public import Theorem.Data.Set.Sets
public import Lemma.Int.DivSub1Sign_2.eq.Zero.of.Ge_0
public import Lemma.Int.DivSub1Sign_2.eq.One.of.Lt_0
public import Theorem.Int.Le0Sub.is.Ge
open Int
public section


@[path]
private lemma main
  {i : ℤ}
  {n : ℕ}
-- given
  (h : i ∈ Ico (-n : ℤ) n) :
-- imply
  Slice.Add_Mul_DivSub1Sign_2 n i ∈ Ico (0 : ℤ) n := by
-- proof
  let ⟨h_le, h_lt⟩ := h
  constructor <;>
  ·
    unfold Slice.Add_Mul_DivSub1Sign_2
    if h_i : i ≥ 0 then
      have := DivSub1Sign_2.eq.Zero.of.Ge_0 h_i
      simp_all
    else
      simp at h_i
      have := DivSub1Sign_2.eq.One.of.Lt_0 h_i
      have := Le0Sub.of.Ge h_le
      simp_all


-- created on 2025-06-26
-- updated on 2026-11-29
