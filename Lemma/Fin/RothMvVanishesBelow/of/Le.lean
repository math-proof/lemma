module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ} [CommRing R]
  {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {a b : ℝ}
-- given
  (hP : rothMvVanishesBelow P x r a)
  (hba : b ≤ a) :
-- imply
  rothMvVanishesBelow P x r b := by
-- proof
  intro i hi
  exact hP i (hi.trans_le hba)


-- created on 2026-10-21
-- updated on 2026-11-29
