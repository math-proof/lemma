module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ} [CommSemiring R] [CommSemiring S]
  (f : R →+* S) {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ}
-- given
  (hP : rothDegreeBoundOver P r) :
-- imply
  rothDegreeBoundOver (MvPolynomial.map f P) r := by
-- proof
  intro k hk h
  apply hP k (MvPolynomial.support_map_subset f P hk)


-- created on 2026-10-21
-- updated on 2026-11-29
