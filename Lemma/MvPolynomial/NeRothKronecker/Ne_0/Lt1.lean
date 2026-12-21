module
public import Lemma.Fin.RothKronecker.eq.Sum_Monomial
public import Lemma.Vector.Eq.Eq_RothKroneckerEncode.All_Lt.All_Lt.Lt1
open MathlibExt.NumberTheory.RothAuxiliary Fin Vector


@[path]
private lemma main
  [Field K]
  {m D : ℕ}
  {P : MvPolynomial (Fin m) K}
-- given
  (h_D : D > 1)
  (h_P : P ≠ 0)
  (h_b : rothKroneckerBounded D P) :
-- imply
  rothKronecker D P ≠ 0 := by
-- proof
  obtain ⟨i, hi⟩ := MvPolynomial.support_nonempty.mpr h_P
  have hci : P.coeff i ≠ 0 := MvPolynomial.mem_support_iff.mp hi
  have hcoeff : (rothKronecker D P).coeff (rothKroneckerEncode D fun h ↦ i h) =
      P.coeff i := by
    rw [RothKronecker.eq.Sum_Monomial, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    ·
      simp
    ·
      intro j hj hji
      have henc : rothKroneckerEncode D (fun h ↦ j h) ≠
          rothKroneckerEncode D (fun h ↦ i h) := by
        intro heq
        apply hji
        apply Finsupp.ext
        intro h
        exact congrFun
          (Eq.Eq_RothKroneckerEncode.All_Lt.All_Lt.Lt1
            h_D (h_b j hj) (h_b i hi) heq) h
      simp [henc]
    ·
      exact fun hnot ↦ (hnot hi).elim
  intro hz
  have := congrArg (fun Q : Polynomial K ↦ Q.coeff (rothKroneckerEncode D fun h ↦ i h)) hz
  rw [hcoeff, Polynomial.coeff_zero] at this
  exact hci this


-- created on 2026-10-21
-- updated on 2026-11-29
