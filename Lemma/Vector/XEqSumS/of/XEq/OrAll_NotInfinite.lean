import Lemma.Hyperreal.XEqSumS.of.All_XEq.OrAll_NotInfinite
import Lemma.Vector.Sum.eq.Sum_Get
import Lemma.Vector.XEq.is.All_XEqGetS
open Hyperreal Vector


@[path]
private lemma main
  {a b : List.Vector ℝ* n}
-- given
  (h_or :
    (∀ i : Fin n, ¬(b[i] → ∞)) ∨
    (b ≥ 0) ∨
    (b ≤ 0))
  (h_xeq : a ≈ b) :
-- imply
  a.sum ≈ b.sum := by
-- proof
  rw [Sum.eq.Sum_Get, Sum.eq.Sum_Get (v := b)]
  apply XEqSumS.of.All_XEq.OrAll_NotInfinite
  ·
    have h := h_or
    obtain h_fin | h_ge | h_le := h
    ·
      exact Or.inl fun i => h_fin i
    ·
      apply Or.inr
      apply Or.inl
      intro i
      refine ge_iff_le.mpr ?_
      convert h_ge i
      exact (EqGet0_0.fin (α := ℝ*) i).symm
    ·
      apply Or.inr
      apply Or.inr
      intro i
      convert h_le i
      exact (EqGet0_0.fin (α := ℝ*) i).symm
  ·
    intro i
    exact All_XEqGetS.of.XEq h_xeq i

@[path]
private lemma Fun
  {a b : Fin n → ℝ*}
-- given
  (h_or :
    (∀ i : Fin n, ¬(b[i] → ∞)) ∨
    (b ≥ 0) ∨
    (b ≤ 0))
  (h_xeq : a ≈ b) :
-- imply
  a.sum ≈ b.sum := by
-- proof
  simp only [Function.sum, finsum_eq_sum_of_fintype]
  apply XEqSumS.of.All_XEq.OrAll_NotInfinite
  ·
    have h := h_or
    obtain h_fin | h_ge | h_le := h
    ·
      exact Or.inl h_fin
    ·
      exact Or.inr (Or.inl h_ge)
    ·
      exact Or.inr (Or.inr h_le)
  ·
    intro i
    exact h_xeq i


-- created on 2026-07-26
-- updated on 2026-11-30
