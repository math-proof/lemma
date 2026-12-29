import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod


@[path]
private lemma main
  [CommRing α]
  {n : ℕ}
  {A B : α ^ (n × n)}
-- given
  (h : A = B) :
-- imply
  A⁻¹ = B⁻¹ := by
-- proof
  rw [h]


-- created on 2020-02-11
-- updated on 2026-12-28
