import Syntax.Order.Sup
import Initialize.Tactic.Attr.Basic
import Theorem.Data.Set.Sets


@[path]
private lemma main
  {α : Type*}
  {S : Set α}
  {f : α → ℝ}
-- given
  (hbdd : sup[z | z ∈ S] f z < ∞) :
-- imply
  ∀ x ∈ S, sSup (f '' S) ≥ f x := by
-- proof
  intro x hx
  exact le_csSup hbdd (Set.mem_image_of_mem f hx)


-- created on 2019-09-16
