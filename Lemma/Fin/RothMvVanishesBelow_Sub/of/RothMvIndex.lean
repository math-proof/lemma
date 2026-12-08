module
public import Theorem.Fin.CoeffRothTranslateM.eq.EvalRothMvHasse
public import Theorem.Fin.RothMvHasse_RothMvHasse.eq.SMul_RothMvHasse.of.RothMvIndex
public import Lemma.Fin.RothMvWeightAdd.eq.AddRothSMvWeight.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin


/--
attribute generated:
- [path](?lemma=Fin.RothMvVanishesBelow_Sub.of.RothMvIndex)

[rothMvVanishesBelow_hasse](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {m : ℕ}
  {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
-- given
  (hP : rothMvVanishesBelow P x r t)
  (i : RothMvIndex m) :
-- imply
  rothMvVanishesBelow (rothMvHasse i P) x r (t - rothMvWeight r i) := by
-- proof
  intro j hj
  rw [CoeffRothTranslateM.eq.EvalRothMvHasse,
    RothMvHasse_RothMvHasse.eq.SMul_RothMvHasse.of.RothMvIndex]
  have hw : rothMvWeight r (i + j) < t := by
    rw [RothMvWeightAdd.eq.AddRothSMvWeight.of.RothMvIndex]
    linarith
  have hz := hP (i + j) hw
  rw [CoeffRothTranslateM.eq.EvalRothMvHasse] at hz
  simp [hz]


-- created on 2026-10-21
-- updated on 2026-12-08
