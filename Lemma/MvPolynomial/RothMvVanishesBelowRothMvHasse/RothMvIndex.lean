module
public import Lemma.Fin.CoeffRothTranslateM.eq.EvalRothMvHasse
public import Lemma.MvPolynomial.RothMvHasse_RothMvHasse.eq.SMul_RothMvHasseAdd.RothMvIndex.MvPolynomialFin
public import Lemma.Vector.RothMvWeight_Add.eq.Add_RothMvWeight.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin


/--
attribute generated:
- [path](?lemma=MvPolynomial.RothMvVanishesBelowRothMvHasse.RothMvIndex)

[rothMvVanishesBelow_hasse](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {m : ℕ}
  {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
-- given
  (h_P : rothMvVanishesBelow P x r t)
  (i : RothMvIndex m) :
-- imply
  rothMvVanishesBelow (rothMvHasse i P) x r (t - rothMvWeight r i) := by
-- proof
  intro j hj
  rw [CoeffRothTranslateM.eq.EvalRothMvHasse,
    RothMvHasse_RothMvHasse.eq.SMul_RothMvHasseAdd.RothMvIndex.MvPolynomialFin]
  have hw : rothMvWeight r (i + j) < t := by
    rw [Vector.RothMvWeight_Add.eq.Add_RothMvWeight.RothMvIndex]
    linarith
  have hz := h_P (i + j) hw
  rw [CoeffRothTranslateM.eq.EvalRothMvHasse] at hz
  simp [hz]


-- created on 2026-10-21
-- updated on 2026-12-09
