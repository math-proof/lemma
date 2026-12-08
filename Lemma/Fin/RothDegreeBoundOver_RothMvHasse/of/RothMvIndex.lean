module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Fin.CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin


/--
attribute generated:
- [path](?lemma=Fin.RothDegreeBoundOver_RothMvHasse.of.RothMvIndex)

[rothDegreeBoundOver_hasse](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [CommSemiring R]
  {m : ℕ}
  {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ}
-- given
  (hP : rothDegreeBoundOver P r)
  (i : RothMvIndex m) :
-- imply
  rothDegreeBoundOver (rothMvHasse i P) r := by
-- proof
  intro k hk h
  have hcoeff := MvPolynomial.mem_support_iff.mp hk
  rw [CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex] at hcoeff
  have hPk : P.coeff (k + i) ≠ 0 := by
    intro hz
    apply hcoeff
    rw [hz, mul_zero]
  apply (Nat.le_add_right (k h) (i h)).trans
  apply hP (k + i) _ h
  ·
    apply MvPolynomial.mem_support_iff.mpr hPk


-- created on 2026-10-21
-- updated on 2026-12-08
