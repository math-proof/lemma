import Structure.Data.Tensor.Defs


@[path]
private lemma main
  {s s' : List ℕ}
-- given
  (h : s = s')
  (X : Tensor α s) :
-- imply
  (cast (congrArg (Tensor α) h) X).data.val = X.data.val := by
-- proof
  subst h
  rfl

@[path]
private lemma ndarray
  {s s' : List ℕ}
-- given
  (h : s = s')
  (X : NDArray α s) :
-- imply
  (cast (congrArg (NDArray α) h) X).data =
    cast (congrArg (fun n => Fin n → α) (congrArg List.prod h)) X.data := by
-- proof
  subst h
  rfl


-- created on 2026-10-07
-- updated on 2026-12-11
