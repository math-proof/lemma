import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector


@[path]
private lemma main
  {n : ℕ}
  {x y : α}
  {v : List.Vector α n} :
-- imply
  (x ::ᵥ v).push y = x ::ᵥ v.push y := by
-- proof
  induction n <;> rfl

@[path]
private lemma Fun
  {x y : α}
  {v : Fin n → α} :
-- imply
  (v.cons x).push y = (v.push y).cons x :=
-- proof
  (Fin.cons_snoc_eq_snoc_cons x v y).symm


-- created on 2024-12-22
-- updated on 2026-11-29
