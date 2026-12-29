import Structure.Data.Tensor.Defs


/--
attribute generated:
- [path](?lemma=Tensor.DataCast.eq.Cast_Data.of.Eq)
- [comm 1](?lemma=Tensor.Cast_Data.eq.DataCast.of.Eq)
-/
@[path, comm 1]
private lemma main
-- given
  (h : s = s')
  (X : Tensor α s) :
-- imply
  (cast (congrArg (Tensor α) h) X).data =
    cast (congrArg (List.Vector α) (congrArg List.prod h)) X.data := by
-- proof
  aesop

@[path, comm 1]
private lemma ndarray
-- given
  (h : s = s')
  (X : NDArray α s) :
-- imply
  (cast (congrArg (NDArray α) h) X).data =
    cast (congrArg (fun n => Fin n → α) (congrArg List.prod h)) X.data := by
-- proof
  subst h
  rfl


-- created on 2025-07-24
-- updated on 2026-12-28
