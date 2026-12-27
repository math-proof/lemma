import Def.Analysis.Real.Limits.Basic
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [LinearOrder α]
  [Zero α]
  [One α]
  [NoMaxOrder α]
  [ZeroLEOneClass α]
  [NeZero (1 : α)]
-- given
  (f : α → ℝ)
  (a : ℝ)
  (h : lim[x → ∞] f x = a) :
-- imply
  ∀ ε > 0, ∃ N > 0, ∀ x > N, |f x - a| < ε := by
-- proof
  intro ε hε
  obtain ⟨N, H⟩ := Metric.tendsto_atTop'.mp h ε hε
  refine ⟨max N 1, lt_max_of_lt_right zero_lt_one, fun x hx => ?_⟩
  simpa [Real.dist_eq] using H x (lt_of_le_of_lt (le_max_left N 1) hx)


-- created on 2020-04-04
-- updated on 2026-12-27
