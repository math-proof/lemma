import Lemma.Hyperreal.ImpSub.is.Le0Mk.et.EqStdPart
open Hyperreal


@[path]
private lemma main
-- given
  (x : ℝ*) :
-- imply
  (∃ r : ℝ, (x - r) → 0) ↔ ¬x → ∞ := by
-- proof
  simp [ImpSub.is.Le0Mk.et.EqStdPart]


-- created on 2025-12-18
