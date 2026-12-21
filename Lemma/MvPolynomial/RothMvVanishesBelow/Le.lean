module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary
open MathlibExt.NumberTheory.RothAuxiliary


@[path]
private lemma main
  [CommRing R]
  {m : ℕ}
  {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {a b : ℝ}
-- given
  (h_P : rothMvVanishesBelow P x r a)
  (h_ba : b ≤ a) :
-- imply
  rothMvVanishesBelow P x r b := by
-- proof
  intro i hi
  exact h_P i (hi.trans_le h_ba)


-- created on 2026-10-21
-- updated on 2026-11-29
