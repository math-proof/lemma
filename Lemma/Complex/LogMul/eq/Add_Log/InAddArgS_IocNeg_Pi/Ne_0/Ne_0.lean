import Initialize.Tactic.Attr.Basic
import Abbrev.Analysis.Real.Numbers
import Theorem.Data.Set.Sets


@[path]
private lemma main
  {x y : ℂ}
-- given
  (h_x₀ : x ≠ 0)
  (h_y₀ : y ≠ 0)
  (h : x.arg + y.arg ∈ Ioc (-π) π) :
-- imply
  (x * y).log = x.log + y.log :=
-- proof
  Complex.log_mul h_x₀ h_y₀ h


-- created on 2025-12-03
-- updated on 2026-12-17
