module
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Lemma.Polynomial.CoeffRothLastEquiv_RothMvHasse_RothLastIndex.eq.RothMvHasse_CoeffHasseDerivRothLastEquiv.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Polynomial Fin


private lemma mvHasse_zero
  [CommSemiring R]
  {m : ℕ}
-- given
  (i : RothMvIndex m) :
-- imply
    rothMvHasse i (0 : MvPolynomial (Fin m) R) = 0 := by
-- proof
  simp [rothMvHasse]

private lemma mvHasse_add
  [CommSemiring R]
  {m : ℕ}
-- given
  (i : RothMvIndex m)
  (P Q : MvPolynomial (Fin m) R) :
-- imply
    rothMvHasse i (P + Q) = rothMvHasse i P + rothMvHasse i Q := by
-- proof
  ext k
  simp only [mvHasse_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]

private lemma mvHasse_smul
  [CommSemiring R]
  {m : ℕ}
-- given
  (i : RothMvIndex m)
  (c : R)
  (P : MvPolynomial (Fin m) R) :
-- imply
    rothMvHasse i (c • P) = c • rothMvHasse i P := by
-- proof
  ext k
  simp only [mvHasse_coeff, MvPolynomial.coeff_smul, smul_eq_mul]
  ring

private lemma mvHasse_finset_sum
  [CommSemiring R]
  {m : ℕ}
-- given
  (s : Finset ι)
  (i : RothMvIndex m)
  (P : ι → MvPolynomial (Fin m) R) :
-- imply
    rothMvHasse i (∑ a ∈ s, P a) = ∑ a ∈ s, rothMvHasse i (P a) := by
-- proof
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [mvHasse_zero]
  | @insert a s ha ih =>
    simp [ha, mvHasse_add, ih]

/--
[rothLastEquiv_hasse_of_tensor_decomposition](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {n k : ℕ}
  {Q : Polynomial (MvPolynomial (Fin n) ℚ)}
  {f : Fin k → MvPolynomial (Fin n) ℚ}
  {g : Fin k → ℚ[X]}
-- given
  (h : Q = ∑ j : Fin k, C f[j] * map MvPolynomial.C g[j])
  (i : RothMvIndex n)
  (a : ℕ) :
-- imply
  rothLastEquiv ℚ n
    (rothMvHasse (rothLastIndex i a) ((rothLastEquiv ℚ n).symm Q)) =
    ∑ j : Fin k, C (rothMvHasse i f[j]) * map MvPolynomial.C (hasseDeriv a g[j]) := by
-- proof
  ext b l
  rw [CoeffRothLastEquiv_RothMvHasse_RothLastIndex.eq.RothMvHasse_CoeffHasseDerivRothLastEquiv.of.RothMvIndex,
    AlgEquiv.apply_symm_apply, finsetSum_coeff]
  simp only [coeff_C_mul, hasseDeriv_coeff]
  rw [h, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_map]
  rw [← MvPolynomial.C_eq_coe_nat, ← MvPolynomial.smul_eq_C_mul,
    mvHasse_smul, mvHasse_finset_sum, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_sum]
  rw [Finset.smul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hf : f[j] * MvPolynomial.C (g[j].coeff (b + a)) =
    g[j].coeff (b + a) • f[j] := by
    rw [MvPolynomial.smul_eq_C_mul]
    ring
  rw [hf, mvHasse_smul, MvPolynomial.coeff_smul]
  simp only [smul_eq_mul]
  rw [mul_comm (rothMvHasse i f[j]), MvPolynomial.coeff_C_mul,
    hasseDeriv_coeff]
  ring


-- created on 2026-10-21
-- updated on 2026-12-14
