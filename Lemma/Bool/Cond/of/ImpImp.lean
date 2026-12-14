import Lemma.Bool.NotImp.is.And_Not
import Lemma.Bool.Imp.is.ImpNotS
import Lemma.Bool.False.AndNot
open Bool Nat


@[path]
private lemma main
  {p q : Prop}
-- given
  (h : (p → q) → p) :
-- imply
  p := by
-- proof
  by_contra hq
  apply False.AndNot
  constructor
  · exact hq
  · exact (And_Not.of.NotImp ((ImpNotS.of.Imp h) hq)).left


-- created on 2024-07-01
-- updated on 2026-12-14
