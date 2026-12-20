module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Lemma.MvPolynomial.NatAbsCoeff.le.RothMvL1.RothMvIndex.MvPolynomialFin_Int
open MathlibExt.NumberTheory.RothAuxiliary
open Fin MvPolynomial
public section


@[path]
private lemma main
  {m : ℕ} {P : MvPolynomial (Fin m) ℤ}
-- given
  (hP : P ≠ 0) :
-- imply
  0 < rothMvL1 P := by
-- proof
  obtain ⟨i, hi⟩ := MvPolynomial.support_nonempty.mpr hP
  exact (Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hi)).trans_le
    (NatAbsCoeff.le.RothMvL1.RothMvIndex.MvPolynomialFin_Int P i)


-- created on 2026-10-21
-- updated on 2026-11-29
