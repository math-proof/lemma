import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part15
open BoundedInterval
@[path]
private lemma main
  {I : BoundedInterval}
  {x : ℝ}
-- given
  (h₀ : x ∈ I.toSet) :
-- imply
  x ∈ (I.bisect.snd).toSet ↔ x ≥ I.midpoint :=
-- proof
  BoundedInterval.mem_bisect_snd_iff I x h₀


-- created on 2026-10-22
-- updated on 2026-12-31
