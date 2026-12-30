import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Appendix_B_1.Part8
import Abbrev.PosintDecimal.Nat.Nat.PosintDecimal
open AppendixB
open AppendixB.PosintDecimal


/--
[PosintDecimal.congr](https://github.com/teorth/analysis/blob/main/Analysis/Appendix_B_1.lean)
-/
@[path]
private lemma main
  {p q:PosintDecimal}
-- given
  (h: p.digits.length = q.digits.length)
  (h': ∀ (n:ℕ) (h₁ : n < p.digits.length) (h₂: n < q.digits.length), p.digits.get ⟨ n, h₁ ⟩ = q.digits.get ⟨ n, h₂ ⟩) :
-- imply
  p = q :=
-- proof
  AppendixB.PosintDecimal.congr h h'


-- created on 2026-10-22
