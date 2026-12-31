import Lemma.List.Prod.eq.MulGet_0ProdTail.GtLength_0
open List Nat


@[path]
private lemma main
  [One α] [CommMagma α]
  {s : List α}
-- given
  (h : s.length > 0) :
-- imply
  s.prod = s.tail.prod * s[0] := by
-- proof
  simpa [mul_comm] using Prod.eq.MulGet_0ProdTail.GtLength_0 h


-- created on 2025-10-20
-- updated on 2026-12-04
