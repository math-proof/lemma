import Lemma.Vector.ArraySlice.as.GetSplitAt_1.of.GtGet_0.GtLength_0.Eq_ProdTail
import Instance.HEqual.FunctionFin.FunctionFin
open Vector List Bool


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h_eq_i : i = i')
  (h_n : n = s.tail.prod)
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (v : List.Vector α s.prod) :
-- imply
  have : i < (s.take 1).prod := by rwa [ProdTake_1.eq.Get_0.of.GtLength_0 h_s]
  (v.splitAt 1)[i] ≃ v.array_slice (i' * n) n := by
-- proof
  rw [← h_eq_i]
  apply GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0.Eq_ProdTail h_n h_s h_i

@[path]
private lemma Fun
  {s : List ℕ}
-- given
  (h_eq_i : i = i')
  (h_n : n = s.tail.prod)
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (v : Fin s.prod → α) :
-- imply
  have : i < (s.take 1).prod := by rwa [ProdTake_1.eq.Get_0.of.GtLength_0 h_s]
  (v.splitAt 1)[i] ＝ v.array_slice (i' * n) n := by
-- proof
  rw [← h_eq_i]
  apply SEq.of.SEq.SEq (Vector := fun k => Fin k → α)
    (c := v.array_slice (i * s.tail.prod) s.tail.prod)
  ·
    apply GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0.fun (h_s := h_s) (v := v)
    exact h_i
  ·
    apply SEqArraySliceS.of.Eq.Eq.fun
    · rw [h_n]
    · exact h_n


-- created on 2025-07-15
-- updated on 2026-12-07
