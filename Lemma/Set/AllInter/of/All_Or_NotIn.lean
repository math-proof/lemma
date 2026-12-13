import Def.Tactic.Logic.Part4
import Lemma.Set.All.All_Or_NotIn
import Lemma.Set.NotIn_Inter.of.OrNotSIn
import Lemma.Bool.OrOr.is.Or_Or
import Lemma.Bool.Imp.is.Or_Not
open Set Bool


@[path]
private lemma main
  {A B : Set α}
  {f : α → Prop}
-- given
  (h : ∀ x ∈ A, f x ∨ x ∉ B) :
-- imply
  ∀ x ∈ A ∩ B, f x := by
-- proof
  apply All.All_Or_NotIn.of_or_notin
  intro e
  mpr [NotIn_Inter.of.OrNotSIn]
  rw [Or.comm (a := e ∉ A)]
  rw [Or_Or.is.OrOr]
  specialize h e
  apply Or_Not.of.Imp h


-- created on 2019-02-07
