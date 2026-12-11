import Lemma.Vector.GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0
import Lemma.Vector.SEqArraySliceS.of.Eq.Eq
import Instance.HEqual.FunctionFin.FunctionFin
open Vector List Bool


/--
attribute generated:
- [path](?lemma=Vector.ArraySlice.as.GetSplitAt_1.of.GtGet_0.GtLength_0.Eq_ProdTail)
- [comm](?lemma=Vector.GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0.Eq_ProdTail)
- [cast](?lemma=Vector.ArraySlice.eq.Cast_GetSplitAt_1.of.GtGet_0.GtLength_0.Eq_ProdTail)
-/
@[path, comm, cast]
private lemma main
  {s : List ℕ}
-- given
  (h_n : n = s.tail.prod)
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (v : List.Vector α s.prod) :
-- imply
  have : i < (s.take 1).prod := by rwa [ProdTake_1.eq.Get_0.of.GtLength_0 h_s]
  v.array_slice (i * n) n ≃ (v.splitAt 1)[i] := by
-- proof
  intro h_i'
  have := GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0 h_s h_i v
  apply SEq.of.SEq.SEq _ this
  apply SEqArraySliceS.of.Eq.Eq <;>
    rw [h_n]

@[path]
private lemma Fun
  {s : List ℕ}
-- given
  (h_n : n = s.tail.prod)
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (v : Fin s.prod → α) :
-- imply
  have : i < (s.take 1).prod := by rwa [ProdTake_1.eq.Get_0.of.GtLength_0 h_s]
  v.array_slice (i * n) n ＝ (v.splitAt 1)[i] := by
-- proof
  intro h_i'
  apply SEq.of.SEq.SEq (Vector := fun k => Fin k → α) _
    ((GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0.fun)
      h_s
      h_i
      v)
  apply SEqArraySliceS.of.Eq.Eq.fun <;>
    rw [h_n]


-- created on 2025-07-12
-- updated on 2026-12-05
