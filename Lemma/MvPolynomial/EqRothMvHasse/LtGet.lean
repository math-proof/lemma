module
public import Theorem.GetElem.EqGet.Fin.FunctionFin
public import Lemma.Fin.CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin


/--
attribute generated:
- [path](?lemma=MvPolynomial.EqRothMvHasse.LtGet)

[rothMvHasse_eq_zero_of_exponent_gt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [CommSemiring R]
  {m : ℕ}
  {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ}
  {i : RothMvIndex m} {h : Fin m}
-- given
  (h_P : rothDegreeBoundOver P r)
  (h_i : r[h] < i h) :
-- imply
  rothMvHasse i P = 0 := by
-- proof
  ext k
  rw [CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hnot : k + i ∉ P.support := by
    intro hmem
    have := h_P (k + i) hmem h
    simp only [Finsupp.add_apply] at this
    simp only [GetElem.fin] at h_i
    omega
  rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]


-- created on 2026-10-21
-- updated on 2026-12-07
