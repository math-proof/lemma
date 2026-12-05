import Lemma.Hyperreal.XEqDivS.of.XEq.XEq.NotInfinitesimal
import Lemma.Vector.GetDiv.eq.DivGet
import Lemma.Vector.XEqSumS.of.XEq.OrAll_NotInfinite
open Hyperreal Vector


@[path]
private lemma main
  {a b : List.Vector ℝ* n}
-- given
  (h_pos : b ≥ 0)
  (h_not_sum : ¬(b.sum → 0))
  (h : a ≈ b) :
-- imply
  a / a.sum ≈ b / b.sum := by
-- proof
  have h_sum := XEqSumS.of.XEq.OrAll_NotInfinite (Or.inr (Or.inl h_pos)) h
  have h_not_sum_a := NotInfinitesimal.of.NotInfinitesimal.XEq h_sum h_not_sum
  refine Vector.XEq.of.All_XEqGetS.fin ?_
  intro i
  simp [GetDiv.eq.DivGet.fin]
  if hi : a.get i → 0 then
    have hi' := Infinitesimal.of.Infinitesimal.XEq (All_XEqGetS.of.XEq h i) hi
    apply XEq.of.OrAndS
    left
    constructor
    .
      apply InfinitesimalDiv.of.Infinitesimal.NotInfinitesimal hi h_not_sum_a
    .
      apply InfinitesimalDiv.of.Infinitesimal.NotInfinitesimal hi' h_not_sum
  else
    apply XEqDivS.of.XEq.XEq.NotInfinitesimal h_not_sum (All_XEqGetS.of.XEq h i) h_sum

@[path]
private lemma Fun
  {a b : Fin n → ℝ*}
-- given
  (h_pos : b ≥ 0)
  (h_not_sum : ¬(b.sum → 0))
  (h : a ≈ b) :
-- imply
  a / a.sum ≈ b / b.sum := by
-- proof
  have h_sum : a.sum ≈ b.sum := by
    apply XEqSumS.of.XEq.OrAll_NotInfinite.fun
    · exact Or.inr (Or.inl h_pos)
    · exact h
  have h_not_sum_a := NotInfinitesimal.of.NotInfinitesimal.XEq h_sum h_not_sum
  refine Vector.XEq.of.All_XEqGetS.fun ?_
  intro i
  have h_i : a[i] ≈ b[i] := by
    apply All_XEqGetS.of.XEq.fun
    exact h
  simp
  if hi : a[i] → 0 then
    have hi' := Infinitesimal.of.Infinitesimal.XEq h_i hi
    apply XEq.of.OrAndS
    left
    constructor
    .
      apply InfinitesimalDiv.of.Infinitesimal.NotInfinitesimal hi h_not_sum_a
    .
      apply InfinitesimalDiv.of.Infinitesimal.NotInfinitesimal hi' h_not_sum
  else
    apply XEqDivS.of.XEq.XEq.NotInfinitesimal h_not_sum h_i h_sum


-- created on 2026-07-26
-- updated on 2026-12-05
