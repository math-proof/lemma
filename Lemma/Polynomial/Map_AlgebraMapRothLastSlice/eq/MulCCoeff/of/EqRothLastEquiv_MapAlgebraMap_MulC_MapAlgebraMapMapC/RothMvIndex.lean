module
public import Lemma.Fin.CoeffRothLastSlice.eq.CoeffRothLastIndex.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin Polynomial


/--
[rothLastSlice_map_eq_C_mul_of_factorization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {U : MvPolynomial (Fin (n + 1)) ℤ}
  {V : MvPolynomial (Fin n) ℤ}
  {W : ℚ[X]}
-- given
  (i : RothMvIndex n)
  (hfactor :
    rothLastEquiv ℚ n (MvPolynomial.map (algebraMap ℤ ℚ) U) =
      C (MvPolynomial.map (algebraMap ℤ ℚ) V) * map MvPolynomial.C W) :
-- imply
  map (algebraMap ℤ ℚ) (rothLastSlice U i) =
    C (V.coeff i : ℚ) * W := by
-- proof
  ext a
  have hcoeff := congrArg
    (fun Q : Polynomial (MvPolynomial (Fin n) ℚ) ↦ (Q.coeff a).coeff i) hfactor
  rw [coeff_map, CoeffRothLastSlice.eq.CoeffRothLastIndex.of.RothMvIndex]
  rw [CoeffCoeffRothLastEquiv.eq.CoeffRothLastIndex.of.RothMvIndex,
    MvPolynomial.coeff_map] at hcoeff
  simp only [coeff_C_mul, coeff_map] at hcoeff
  rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at hcoeff
  simpa [mul_comm] using hcoeff


-- created on 2026-10-21
-- updated on 2026-12-13
