import Lemma.List.ProdTake_1.eq.Get_0.of.GtLength_0
import Def.Data.Vector.Basic.Part2
import Structure.Data.Tensor.Defs
open List


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (X : Tensor α s)
  (i : Fin s[0]) :
-- imply
  i < (X.data.splitAt 1).length := by
-- proof
  simp [List.Vector.length]
  simp [ProdTake_1.eq.Get_0.of.GtLength_0 h]

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (X : NDArray α s)
  (i : Fin s[0]) :
-- imply
  i < (Function.splitAt X.data 1).length := by
-- proof
  simp [Function.length]
  rwa [ProdTake_1.eq.Get_0.of.GtLength_0 h]


-- created on 2025-11-01
-- updated on 2026-12-08
