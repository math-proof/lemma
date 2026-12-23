import Syntax.Order.Sup
import Initialize.Tactic.Attr.Basic
import Theorem.Data.Set.Sets


@[path]
private lemma main
  {a b M : ℝ}
  {f : ℝ → ℝ}
-- given
  (hab : a < b)
  (hbdd : sup[z | z ∈ Set.Ioo a b] f z < ∞)
  (h : M = sSup (f '' Set.Ioo a b)) :
-- imply
  ∀ x ∈ Set.Ioo a b, M ≥ f x := by
-- proof
  intro x hx
  apply (csSup_le_iff hbdd ((Set.nonempty_Ioo.mpr hab).image f)).mp h.symm.le
  exact Set.mem_image_of_mem f hx


-- created on 2018-12-27
