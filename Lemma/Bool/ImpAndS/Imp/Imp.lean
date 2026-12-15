import Lemma.Bool.Imp_And.Imp.Imp
import Lemma.Bool.Imp.Imp
open Bool


@[path]
private lemma main
-- given
  (h₀ : p₀ → q₀)
  (h₁ : p₁ → q₁) :
-- imply
  p₀ ∧ p₁ → q₀ ∧ q₁ := by
-- proof
  apply Imp_And.Imp.Imp
  ·
    have : p₀ ∧ p₁ → p₀ := by tauto
    exact Imp.Imp this h₀
  ·
    have : p₀ ∧ p₁ → p₁ := by tauto
    exact Imp.Imp this h₁


-- created on 2018-02-02
-- updated on 2026-12-15
