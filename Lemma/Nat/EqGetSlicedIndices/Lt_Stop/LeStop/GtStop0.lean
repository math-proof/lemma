import Lemma.Nat.LengthSlicedIndices.eq.Stop.LeStop.GtStop0
import Lemma.Nat.GetSlicedIndices.eq.Add.Lt.LeAddS.Lt_Add
open List Nat


@[path]
private lemma main
-- given
  (h_start : stop > 0)
  (h_stop : stop ≤ n)
  (h_i : i < stop) :
-- imply
  have := LengthSlicedIndices.eq.Stop.LeStop.GtStop0 (by simp_all) h_stop
  (Nat.sliced_indices (step := 1) h_start h_stop (by simp))[i]'(by simp_all) = i :=
-- proof
  GetSlicedIndices.eq.Add.Lt.LeAddS.Lt_Add (by simpa using h_start) (by simpa using h_stop) h_i


-- created on 2025-08-04
-- updated on 2027-01-01
