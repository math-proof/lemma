module
public import Lemma.MvPolynomial.NatAbsCoeff.le.RothMvL1.RothMvIndex.MvPolynomialFin_Int
open MathlibExt.NumberTheory.RothAuxiliary Fin MvPolynomial


@[path]
private lemma main
  {m : ℕ} {P : MvPolynomial (Fin m) ℤ}
-- given
  (h_P : P ≠ 0) :
-- imply
  rothMvL1 P > 0 := by
-- proof
  obtain ⟨i, hi⟩ := MvPolynomial.support_nonempty.mpr h_P
  exact (Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hi)).trans_le
    (NatAbsCoeff.le.RothMvL1.RothMvIndex.MvPolynomialFin_Int P i)


-- created on 2026-10-21
-- updated on 2026-11-29
