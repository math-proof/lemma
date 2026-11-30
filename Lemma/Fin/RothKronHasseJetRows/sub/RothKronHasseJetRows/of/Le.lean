module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m k : ℕ}
  (D : ℕ) (f : Fin k → MvPolynomial (Fin m) ℚ)
  {s t : ℕ}
-- given
  (hst : s ≤ t) :
-- imply
  rothKronHasseJetRows D f s ⊆ rothKronHasseJetRows D f t := by
-- proof
  rintro v ⟨i, hi, rfl⟩
  exact ⟨i, hi.trans hst, rfl⟩


-- created on 2026-10-21
-- updated on 2026-11-29
