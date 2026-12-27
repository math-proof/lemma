import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_11_9.Part3
open Chapter11


/--
[AntiderivOn.mono](https://github.com/teorth/analysis/blob/main/Analysis/Section_11_9.lean)
-/
@[path]
private lemma main
  {F f : ℝ → ℝ}
  {I J : Chapter11.BoundedInterval}
-- given
  (h₀ : AntiderivOn F f I)
  (h₁ : J ⊆ I) :
-- imply
  AntiderivOn F f J :=
-- proof
  Chapter11.AntiderivOn.mono h₀ h₁


-- created on 2026-10-22
-- updated on 2026-12-27
