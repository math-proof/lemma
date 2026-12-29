import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod


@[path]
private lemma main
  {n : ℕ}
  {A : ℂ ^ (n × n)}
-- given
  (h₀ : A.det ≠ 0) :
-- imply
  (A.det)⁻¹ • A.adjugate = A⁻¹ := by
-- proof
  if h : A.det = 0 then
    exact (h₀ h).elim
  else
    rw [Matrix.inv_def, Ring.inverse_eq_inv']


-- created on 2020-02-12
-- updated on 2026-12-28
