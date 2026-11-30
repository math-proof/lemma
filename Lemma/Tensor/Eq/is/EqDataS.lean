module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.Tensor.Defs.Part4
public section


/--
attribute generated:
- [path](?lemma=Tensor.Eq.is.EqDataS)
- [comm](?lemma=Tensor.Eq.is.EqDataS)
- [mp](?lemma=Tensor.Eq.is.EqDataS)
- [mpr](?lemma=Tensor.Eq.is.EqDataS)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (A B : Tensor α s) :
-- imply
  A = B ↔ A.data = B.data := by
-- proof
  cases A
  cases B
  simp


-- created on 2025-05-06
-- updated on 2026-11-30
