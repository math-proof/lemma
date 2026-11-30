module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ} [Field K]
  (D : ℕ) (h : Fin m) :
-- imply
  rothKronecker D (MvPolynomial.X h : MvPolynomial (Fin m) K) =
    Polynomial.X ^ D ^ (h : ℕ) := by
-- proof
  simp [rothKronecker]


-- created on 2026-10-21
-- updated on 2026-11-29
