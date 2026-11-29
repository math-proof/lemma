module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.LengthMap.eq.Length
open List
public section


@[path]
private lemma main
-- given
  (s : List ℕ) :
-- imply
  (s.map List.range).map List.length = s := by
-- proof
  ext i k
  simp_all


-- created on 2025-06-11
-- updated on 2026-11-29
