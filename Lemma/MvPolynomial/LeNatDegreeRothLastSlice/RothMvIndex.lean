module
public import Lemma.Fin.CoeffRothLastSlice.eq.CoeffRothLastIndex.of.RothMvIndex
public import Lemma.Fin.EqRothLastIndex_Last.of.RothMvIndex
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open MathlibExt.NumberTheory.RothAuxiliary Fin


@[path]
private lemma main
  {n : ℕ}
  {P : MvPolynomial (Fin (n + 1)) ℤ} {r : Fin (n + 1) → ℕ}
-- given
  (h : rothDegreeBound P r)
  (i : RothMvIndex n) :
-- imply
  (rothLastSlice P i).natDegree ≤ r[Fin.last n] := by
-- proof
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro a ha
  rw [CoeffRothLastSlice.eq.CoeffRothLastIndex.of.RothMvIndex]
  by_contra hne
  have hmem : rothLastIndex i a ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have hle := h (rothLastIndex i a) hmem (Fin.last n)
  rw [EqRothLastIndex_Last.of.RothMvIndex] at hle
  change a ≤ r[Fin.last n] at hle
  omega


-- created on 2026-10-21
-- updated on 2026-12-20
