import Def.Data.Tensor.Defs.Part4


/--
attribute generated:
- [path](?lemma=Tensor.MapData.eq.DataMap)
- [comm](?lemma=Tensor.MapData.eq.DataMap)
-/
@[path, comm]
private lemma main
  {f : α → β}
-- given
  (X : Tensor α s) :
-- imply
  X.data.map f = (X.map f).data := by
-- proof
  rfl


-- created on 2026-07-29
