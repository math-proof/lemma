module
public import Lemma.Nat.Ne.of.Gt
public import Lemma.List.HeadD.eq.Get.NeLength_0
open List Nat


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length > 0)
  (h₀ : α) :
-- imply
  s.headD h₀ = s[0] := by
-- proof
  have := Ne.of.Gt h
  apply HeadD.eq.Get.NeLength_0 this


-- created on 2025-05-04
-- updated on 2026-12-30
