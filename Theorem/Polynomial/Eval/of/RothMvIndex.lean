module

public import Mathlib
public import Def.NumberTheory.RothAuxiliary
public import Lemma.Polynomial.CoeffRothLastEquiv_RothMvHasse_RothLastIndex.eq.RothMvHasse_CoeffHasseDerivRothLastEquiv.of.RothMvIndex

public section

open MathlibExt.NumberTheory.RothAuxiliary
open Polynomial


public theorem lastSlice_coeff
  {n : ℕ}
  (P : MvPolynomial (Fin (n + 1)) ℤ)
  (i : RothMvIndex n)
  (a : ℕ) :
    (rothLastSlice P i).coeff a = P.coeff (rothLastIndex i a) := by
  classical
  rw [rothLastSlice, finsetSum_coeff]
  if ha : a ∈ (rothLastEquiv ℤ n P).support then
    rw [Finset.sum_eq_single a]
    ·
      simp [lastEquiv_coeff_coeff]
    ·
      intro b hb hba
      simp [coeff_monomial, hba]
    ·
      exact fun hnot ↦ (hnot ha).elim
  else
    rw [Finset.sum_eq_zero]
    ·
      rw [← lastEquiv_coeff_coeff]
      simpa using (congrArg (fun Q : MvPolynomial (Fin n) ℤ ↦ Q.coeff i)
        (notMem_support_iff.mp ha)).symm
    ·
      intro b hb
      have hba : b ≠ a := fun hba ↦ ha (hba ▸ hb)
      simp [coeff_monomial, hba]

public theorem mvHasse_eval_zero
  {m : ℕ} [CommSemiring R]
  (P : MvPolynomial (Fin m) R)
  (i : RothMvIndex m) :
    MvPolynomial.eval (0 : Fin m → R) (rothMvHasse i P) = P.coeff i := by
  rw [MvPolynomial.eval_zero]
  change (rothMvHasse i P).coeff 0 = P.coeff i
  rw [mvHasse_coeff]
  simp

public theorem lastEquiv_eval
  {n : ℕ} [CommSemiring R]
  (x : Fin n → R)
  (y : R)
  (P : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.eval (Fin.lastCases y x) P =
      eval y (map (MvPolynomial.eval x) (rothLastEquiv R n P)) := by
  have h := MvPolynomial.optionEquivLeft_elim_eval R (Fin n) x y
    ((MvPolynomial.renameEquiv R finSuccEquivLast) P)
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename] at h
  change MvPolynomial.eval _ P = _ at h
  have hfun : (fun z : Fin (n + 1) ↦ Fin.lastCases y x z) =
      (fun z : Option (Fin n) ↦ z.elim y x) ∘ finSuccEquivLast := by
    funext z
    refine Fin.lastCases ?_ (fun j ↦ ?_) z <;> simp
  rw [hfun]
  simpa [rothLastEquiv] using h

/--
[rothLastSlice_hasse_eval](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
public theorem Polynomial.Eval.of.RothMvIndex
  {n : ℕ}
  (P : MvPolynomial (Fin (n + 1)) ℤ)
  (i : RothMvIndex n)
  (a : ℕ)
  (y : ℚ) :
-- imply
  MvPolynomial.eval (Fin.lastCases y (fun _ ↦ (0 : ℚ)))
      (rothMvHasse (rothLastIndex i a)
        (MvPolynomial.map (algebraMap ℤ ℚ) P)) =
    (hasseDeriv a (map (algebraMap ℤ ℚ) (rothLastSlice P i))).eval y := by
-- proof
  rw [lastEquiv_eval]
  congr 1
  apply ext
  intro b
  rw [coeff_map, CoeffRothLastEquiv_RothMvHasse_RothLastIndex.eq.RothMvHasse_CoeffHasseDerivRothLastEquiv.of.RothMvIndex]
  change MvPolynomial.eval (0 : Fin n → ℚ) _ = _
  rw [mvHasse_eval_zero]
  simp only [hasseDeriv_coeff, coeff_map]
  rw [lastSlice_coeff]
  rw [← MvPolynomial.C_eq_coe_nat, ← MvPolynomial.smul_eq_C_mul,
    MvPolynomial.coeff_smul]
  rw [lastEquiv_coeff_coeff, MvPolynomial.coeff_map]
  simp [smul_eq_mul]


-- created on 2026-10-21
-- updated on 2026-11-13
