module
public import Theorem.Polynomial.CoeffRothLastEquiv_RothMvHasse_RothLastIndex.eq.RothMvHasse_CoeffHasseDerivRothLastEquiv.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Polynomial


private lemma lastEquiv_eval
  [CommSemiring R]
  {n : ℕ}
-- given
  (x : Fin n → R)
  (y : R)
  (P : MvPolynomial (Fin (n + 1)) R) :
-- imply
    MvPolynomial.eval (Fin.lastCases y x) P =
      eval y (map (MvPolynomial.eval x) (rothLastEquiv R n P)) := by
-- proof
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
[rothMvHasse_eval_last_of_factorization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {P : MvPolynomial (Fin (n + 1)) ℚ}
  {V : MvPolynomial (Fin n) ℚ}
  {W : ℚ[X]}
-- given
  (hfactor : rothLastEquiv ℚ n P =
    C V * map MvPolynomial.C W)
  (x : Fin n → ℚ)
  (y : ℚ)
  (i : RothMvIndex n)
  (a : ℕ) :
-- imply
  MvPolynomial.eval (Fin.lastCases y x)
    (rothMvHasse (rothLastIndex i a) P) =
    MvPolynomial.eval x (rothMvHasse i V) * (hasseDeriv a W).eval y := by
-- proof
  have hhasse' :
    rothLastEquiv ℚ n (rothMvHasse (rothLastIndex i a) P) =
      C (rothMvHasse i V) * map MvPolynomial.C (hasseDeriv a W) := by
    ext b j
    rw [CoeffRothLastEquiv_RothMvHasse_RothLastIndex.eq.RothMvHasse_CoeffHasseDerivRothLastEquiv.of.RothMvIndex]
    have hderiv : (hasseDeriv a (rothLastEquiv ℚ n P)).coeff b =
        V * MvPolynomial.C ((hasseDeriv a W).coeff b) := by
      rw [hfactor, hasseDeriv_coeff, hasseDeriv_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_map]
      simp
      ring
    rw [hderiv, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    simp only [mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul]
    rw [mvHasse_coeff, mvHasse_coeff]
    simp only [MvPolynomial.coeff_C_mul]
    ring
  have hcomp : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℚ := by
    ext z
    simp
  rw [lastEquiv_eval, hhasse',
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hcomp,
    Polynomial.map_id, Polynomial.eval_mul, Polynomial.eval_C]


-- created on 2026-10-21
-- updated on 2026-12-13
