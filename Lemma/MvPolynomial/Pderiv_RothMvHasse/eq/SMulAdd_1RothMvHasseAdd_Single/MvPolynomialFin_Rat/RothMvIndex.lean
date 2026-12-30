module
public import Lemma.Fin.RothMvHasse_Single1.eq.Pderiv
public import Lemma.MvPolynomial.RothMvHasse_RothMvHasse.eq.SMul_RothMvHasseAdd.RothMvIndex.MvPolynomialFin
open MathlibExt.NumberTheory.RothAuxiliary Fin


/--
attribute generated:
- [path](?lemma=MvPolynomial.Pderiv_RothMvHasse.eq.SMulAdd_1RothMvHasseAdd_Single.MvPolynomialFin_Rat.RothMvIndex)

[roth_pderiv_hasse](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {m : ℕ}
-- given
  (h : Fin m) (i : RothMvIndex m) (P : MvPolynomial (Fin m) ℚ) :
-- imply
  MvPolynomial.pderiv h (rothMvHasse i P) =
    (i h + 1 : ℚ) • rothMvHasse (i + Finsupp.single h 1) P := by
-- proof
  rw [← RothMvHasse_Single1.eq.Pderiv,
    RothMvHasse_RothMvHasse.eq.SMul_RothMvHasseAdd.RothMvIndex.MvPolynomialFin]
  have hprod :
    (∏ b : Fin m,
        (Nat.choose ((i + (Finsupp.single h 1 : RothMvIndex m)) b) (i b) : ℚ)) =
      (i h + 1 : ℚ) := by
    rw [Finset.prod_eq_single h]
    ·
      simp
    ·
      intro b _ hbh
      simp [hbh]
    ·
      simp
  rw [hprod]


-- created on 2026-10-21
-- updated on 2026-12-08
