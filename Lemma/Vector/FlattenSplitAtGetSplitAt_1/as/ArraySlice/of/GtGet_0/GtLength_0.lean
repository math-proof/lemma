import Lemma.Vector.EqFlattenSplitAt
import Lemma.Vector.GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0
import Instance.HEqual.FunctionFin.FunctionFin
open Vector List Bool


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (v : List.Vector α s.prod)
  (d : ℕ) :
-- imply
  have : i < (s.take 1).prod := by rwa [ProdTake_1.eq.Get_0.of.GtLength_0 h_s]
  ((v.splitAt 1)[i].splitAt d).flatten ≃ v.array_slice (i * s.tail.prod) s.tail.prod := by
-- proof
  intro h_i
  have := EqFlattenSplitAt (v.splitAt 1)[i] d
  apply this.trans
  apply GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0
  assumption

@[path]
private lemma Fun
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (v : Fin s.prod → α)
  (d : ℕ) :
-- imply
  have : i < (s.take 1).prod := by simpa [ProdTake_1.eq.Get_0.of.GtLength_0 h_s] using h_i
  Function.flatten ((v.splitAt 1)[i].splitAt d) ＝
    (v.array_slice (i * s.tail.prod) s.tail.prod) := by
-- proof
  intro h_i'
  have ha := EqFlattenSplitAt.fun (v.splitAt 1)[i] d
  have hb := GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0.fun h_s h_i v
  constructor
  · exact ha.1.trans hb.1
  · exact ha.2.trans hb.2


-- created on 2025-07-08
-- updated on 2026-12-09
