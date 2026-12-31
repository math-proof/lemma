import Lemma.List.ProdTakeEraseIdx_1.eq.MulGet_0ProdTakeDrop_2Sub_1.Gt_0.GtLength_0
open List Nat


@[path]
private lemma main
  [CommMonoid α]
  {s : List α}
-- given
  (h_s : s.length > 0)
  (h_d : d > 0) :
-- imply
  ((s.eraseIdx 1).take d).prod = ((s.drop 2).take (d - 1)).prod * s[0] := by
-- proof
  simp [ProdTakeEraseIdx_1.eq.MulGet_0ProdTakeDrop_2Sub_1.Gt_0.GtLength_0 h_s h_d, mul_comm]


-- created on 2025-11-04
-- updated on 2026-12-04
