module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary
open MathlibExt.NumberTheory.RothAuxiliary


@[path]
private lemma main
  {m k s t : ℕ}
-- given
  (D : ℕ) (f : Fin k → MvPolynomial (Fin m) ℚ)
  (h_s_t : s ≤ t) :
-- imply
  rothKronHasseJetRows D f s ⊆ rothKronHasseJetRows D f t := by
-- proof
  rintro v ⟨i, hi, rfl⟩
  exact ⟨i, hi.trans h_s_t, rfl⟩


-- created on 2026-10-21
-- updated on 2026-11-29
