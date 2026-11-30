module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Lemma.Fin.RothMvWeight.ge.Zero.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary
open Fin
public section


@[path]
private lemma main
  {m : ℕ} [CommRing R]
  (P : MvPolynomial (Fin m) R) (x : Fin m → R) (r : Fin m → ℕ)
  {t : ℝ}
-- given
  (ht : t ≤ 0) :
-- imply
  rothMvVanishesBelow P x r t := by
-- proof
  intro i hi
  exact (not_lt_of_ge (RothMvWeight.ge.Zero.of.RothMvIndex r i) (hi.trans_le ht)).elim


-- created on 2026-10-21
-- updated on 2026-11-29
