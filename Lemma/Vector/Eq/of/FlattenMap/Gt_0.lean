import Lemma.Vector.Length.of.FlattenMap.Gt_0
import Lemma.Vector.Eq.of.FlattenMap.Length
open Vector


@[path]
private lemma main
  {a b : List (List.Vector α n)}
-- given
  (h₀ : n > 0)
  (h₁ : (a.map List.Vector.toList).flatten = (b.map List.Vector.toList).flatten) :
-- imply
  a = b := by
-- proof
  have h_Eq := Length.of.FlattenMap.Gt_0 h₀ h₁
  apply Eq.of.FlattenMap.Length h_Eq h₁

@[path]
private lemma Fun
  {a b : List (Fin n → α)}
-- given
  (h₀ : n > 0)
  (h₁ : (a.map Function.val).flatten = (b.map Function.val).flatten) :
-- imply
  a = b := by
-- proof
  apply Eq.of.FlattenMap.Length.fun
  · exact Length.of.FlattenMap.Gt_0.fun
      h₀ h₁
  · exact h₁


-- created on 2025-05-11
-- updated on 2026-12-10
