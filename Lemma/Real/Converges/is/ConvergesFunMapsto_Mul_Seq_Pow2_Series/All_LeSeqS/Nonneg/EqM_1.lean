import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_7_3
open Real Chapter7 Chapter7.Series


/--
[Series.cauchy_criterion](https://github.com/teorth/analysis/blob/main/Analysis/Section_7_3.lean)
-/
@[path]
private lemma main
  {s:Series}
-- given
  (h₀: s.m = 1)
  (h₁:s.nonneg)
  (h₂: ∀ n ≥ 1, s.seq (n+1) ≤ s.seq n) :
-- imply
  s.converges ↔ (fun k ↦ 2^k * s.seq (2^k): Series).converges :=
-- proof
  Chapter7.Series.cauchy_criterion h₀ h₁ h₂


-- created on 2026-10-22
-- updated on 2026-12-31
