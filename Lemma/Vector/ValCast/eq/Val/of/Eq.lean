import Def.FunctionFin.FunctionFin.Eq
import Theorem.Data.List.Mul.Part4


@[path]
private lemma main
  {n m : ℕ}
-- given
  (h : n = m)
  (v : List.Vector α n) :
-- imply
  (cast (congrArg (List.Vector α) h) v).val = v.val := by
-- proof
  subst h
  rfl

@[path]
private lemma Fun
  {n m : ℕ}
-- given
  (h : n = m)
  (v : Fin n → α) :
-- imply
  (v.cast h).val = v.val := by
-- proof
  subst h
  rfl


-- created on 2026-10-07
-- updated on 2026-11-29
