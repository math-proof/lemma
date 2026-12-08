module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
public import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
public import Theorem.GetElem.EqGet.Fin.FunctionFin
public import Lemma.Fin.CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin


/--
attribute generated:
- [path](?lemma=Fin.RothMvHasse.eq.Zero.of.Lt)

[rothMvHasse_eq_zero_of_exponent_gt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [CommSemiring R]
  {m : ℕ}
  {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ}
  {i : RothMvIndex m} {h : Fin m}
-- given
  (hP : rothDegreeBoundOver P r)
  (hi : r[h] < i h) :
-- imply
  rothMvHasse i P = 0 := by
-- proof
  ext k
  rw [CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hnot : k + i ∉ P.support := by
    intro hmem
    have := hP (k + i) hmem h
    simp only [Finsupp.add_apply] at this
    simp only [GetElem.fin] at hi
    omega
  rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]


-- created on 2026-10-21
-- updated on 2026-12-07
