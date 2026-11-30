module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ} [CommRing R]
  (x : Fin m → R) (r : Fin m → ℕ) (t : ℝ) :
-- imply
  rothMvVanishesBelow (0 : MvPolynomial (Fin m) R) x r t := by
-- proof
  intro i _
  simp


-- created on 2026-10-21
-- updated on 2026-11-29
