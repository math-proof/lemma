module

public import Initialize.Tactic.Attr.Basic
public import Def.Data.Tensor.Defs.Part4

public section


/--
| attributes | lemma |
| :---: | :---: |
| path | Tensor.Eq.is.EqDataS |
| comm | Tensor.EqDataS.is.Eq |
| mp | Tensor.EqDataS.of.Eq |
| mpr | Tensor.Eq.of.EqDataS |
-/
@[path, comm, mp, mpr]
private theorem main
-- given
  (A B : Tensor α s) :
-- imply
  A = B ↔ A.data = B.data := by
-- proof
  cases A
  cases B
  simp

-- created on 2025-05-06
