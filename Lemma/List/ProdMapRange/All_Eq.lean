import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod


@[path]
private lemma main
  {n m : ℕ}
  {f g : ℕ → ℂ ^ (m × m)}
-- given
  (h : ∀ i < n, f i = g i) :
-- imply
  ((List.range n).map f).prod = ((List.range n).map g).prod := by
-- proof
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)


-- created on 2020-10-29
