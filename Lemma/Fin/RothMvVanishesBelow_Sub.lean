module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.GetElem.EqGet.Fin.FunctionFin
public import Lemma.Fin.RothMvVanishesBelowNeg
public import Lemma.Fin.RothMvVanishesBelow.of.Le
public import Lemma.Fin.RothMvVanishesBelow_Sum.of.All_RothMvVanishesBelow
public import Lemma.Fin.RothMvVanishesBelow.of.All_RothMvVanishesBelow
public import Lemma.Fin.RothMvVanishesBelow_Sub.of.RothMvIndex
public import Lemma.Fin.RothMvWeightAdd.eq.AddRothSMvWeight.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin


/--
[rothHasseDet_vanishesBelow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {m k : ℕ}
  {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {T : ℝ}
-- given
  (hP : rothMvVanishesBelow P x r T)
  (u v : Fin k → RothMvIndex m) :
-- imply
  rothMvVanishesBelow (rothHasseDet P u v) x r
    ((k : ℝ) * T - ∑ s : Fin k, rothMvWeight r (u ⟨s.1, s.2⟩) -
      ∑ t : Fin k, rothMvWeight r (v ⟨t.1, t.2⟩)) := by
-- proof
  classical
  unfold rothHasseDet
  let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) R) :=
    fun s t ↦ rothMvHasse (u ⟨s.1, s.2⟩ + v ⟨t.1, t.2⟩) P
  change rothMvVanishesBelow M.det x r _
  rw [M.det_apply]
  apply RothMvVanishesBelow_Sum.of.All_RothMvVanishesBelow
  intro σ _
  have hprod := RothMvVanishesBelow.of.All_RothMvVanishesBelow Finset.univ
    (fun s : Fin k ↦ rothMvHasse (u[σ ⟨s.1, s.2⟩] + v ⟨s.1, s.2⟩) P)
    (fun s : Fin k ↦ T - rothMvWeight r (u[σ ⟨s.1, s.2⟩] + v ⟨s.1, s.2⟩))
    (fun s _ ↦ RothMvVanishesBelow_Sub.of.RothMvIndex hP (u[σ ⟨s.1, s.2⟩] + v ⟨s.1, s.2⟩))
  have hprod' : rothMvVanishesBelow (∏ s, M (σ s) s) x r
    ((k : ℝ) * T - ∑ s : Fin k, rothMvWeight r (u ⟨s.1, s.2⟩) -
      ∑ t : Fin k, rothMvWeight r (v ⟨t.1, t.2⟩)) := by
    apply RothMvVanishesBelow.of.Le hprod
    simp only [RothMvWeightAdd.eq.AddRothSMvWeight.of.RothMvIndex,
      Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum : (∑ s : Fin k, rothMvWeight r u[σ ⟨s.1, s.2⟩]) =
        ∑ s : Fin k, rothMvWeight r (u ⟨s.1, s.2⟩) :=
      Equiv.sum_comp σ (fun s : Fin k ↦ rothMvWeight r (u ⟨s.1, s.2⟩))
    rw [hsum]
    linarith
  obtain hsign | hsign := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa [hsign] using hprod'
  · simpa [hsign] using RothMvVanishesBelowNeg hprod'


-- created on 2026-10-21
-- updated on 2026-12-09
