module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ} [CommRing R]
  {P Q : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
-- given
  (hP : rothMvVanishesBelow P x r t)
  (hQ : rothMvVanishesBelow Q x r t) :
-- imply
  rothMvVanishesBelow (P + Q) x r t := by
-- proof
  intro i hi
  rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP i hi, hQ i hi, add_zero]


-- created on 2026-10-21
-- updated on 2026-11-29
