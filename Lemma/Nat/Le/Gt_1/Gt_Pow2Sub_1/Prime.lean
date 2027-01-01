import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.erdos_379.Part2
open Nat


/--
[key_cor](https://github.com/teorth/analysis/blob/main/Analysis/Misc/erdos_379.lean)
-/
@[path]
private lemma main
  {p r:ℕ}
-- given
  (h₀: p.Prime)
  (h₁: p > 2^(r-1))
  (h₂: r > 1) :
-- imply
  r ≤ S (2^(p^r).totient) :=
-- proof
  key_cor h₀ h₁ h₂


-- created on 2026-10-22
-- updated on 2027-01-01
