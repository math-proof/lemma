module
public import Lemma.MvPolynomial.LeNatDegreeRothLastSlice.RothMvIndex
public import Lemma.MvPolynomial.NatAbsCoeff.le.RothMvL1.RothMvIndex.MvPolynomialFin_Int
public import Lemma.Polynomial.RothPolyL1.le.MulAddNatDegree1.of.All_LeNatAbsCoeff
open MathlibExt.NumberTheory.RothAuxiliary Fin Polynomial MvPolynomial


/--
attribute generated:
- [path](?lemma=MvPolynomial.RothPolyL1RothLastSlice.le.MulAddGet_Last_1RothMvL1.RothMvIndex)

[rothPolyL1_lastSlice_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
-- given
  (h_P : rothDegreeBound P r)
  (i : RothMvIndex n) :
-- imply
  rothPolyL1 (rothLastSlice P i) ≤
    (r[(Fin.last n : ℕ)]'(Nat.lt_succ_self n) + 1) * rothMvL1 P :=
-- proof
  calc
    _ ≤ ((rothLastSlice P i).natDegree + 1) * rothMvL1 P :=
      RothPolyL1.le.MulAddNatDegree1.of.All_LeNatAbsCoeff _ _ fun a ↦
        (CoeffRothLastSlice.eq.CoeffRothLastIndex.of.RothMvIndex P i a).symm ▸
          NatAbsCoeff.le.RothMvL1.RothMvIndex.MvPolynomialFin_Int P (rothLastIndex i a)
    _ ≤ (r[(Fin.last n : ℕ)]'(Nat.lt_succ_self n) + 1) * rothMvL1 P :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ (LeNatDegreeRothLastSlice.RothMvIndex h_P i))


-- created on 2026-10-21
-- updated on 2026-12-21
