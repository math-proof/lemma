import Lemma.Vector.EqFlattenSplitAt
import Instance.HEqual.FunctionFin.FunctionFin
open Vector


@[path]
private lemma main
  {s s': List ℕ}
  {v : List.Vector α s.prod}
  {v' : List.Vector α s'.prod}
-- given
  (h : v ≃ v')
  (d : ℕ) :
-- imply
  (v.splitAt d).flatten ≃ (v'.splitAt d).flatten := by
-- proof
  apply (EqFlattenSplitAt v d).trans
  apply SEq.symm
  apply (EqFlattenSplitAt v' d).trans h.symm

@[path]
private lemma Fun
  {s s' : List ℕ}
  {v : Fin s.prod → α}
  {v' : Fin s'.prod → α}
-- given
  (h : v ＝ v')
  (d : ℕ) :
-- imply
  (v.splitAt d).flatten ＝ (v'.splitAt d).flatten := by
-- proof
  have ha := EqFlattenSplitAt.fun v d
  have hb := EqFlattenSplitAt.fun v' d
  constructor
  · exact ha.1.trans (h.1.trans hb.1.symm)
  · exact ha.2.trans (h.2.trans hb.2.symm)


-- created on 2025-07-25
-- updated on 2026-12-09
