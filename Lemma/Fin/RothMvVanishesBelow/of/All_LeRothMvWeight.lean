module
public import Lemma.Fin.RothMvVanishesBelowNeg
public import Lemma.MvPolynomial.RothMvVanishesBelow.Le
public import Lemma.Fin.RothMvVanishesBelow_Max
public import Lemma.MvPolynomial.RothMvVanishesBelowSum.All_RothMvVanishesBelow
public import Lemma.MvPolynomial.RothMvVanishesBelowProd.All_RothMvVanishesBelow
public import Lemma.MvPolynomial.RothMvVanishesBelowRothMvHasse.RothMvIndex
public import Lemma.MvPolynomial.RothMvVanishesBelow.Le_0
open MathlibExt.NumberTheory.RothAuxiliary Fin


/--
[rothHasseDet_vanishesBelow_of_rowWeight_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {m k : ℕ}
  {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {T ρ : ℝ}
  {u : Fin k → RothMvIndex m}
-- given
  (v : Fin k → RothMvIndex m)
  (hP : rothMvVanishesBelow P x r T)
  (hu : ∀ s : Fin k, rothMvWeight r (u ⟨s.1, s.2⟩) ≤ ρ) :
-- imply
  rothMvVanishesBelow (rothHasseDet P u v) x r
    (∑ t : Fin k, max 0 (T - ρ - rothMvWeight r (v ⟨t.1, t.2⟩))) := by
-- proof
  classical
  unfold rothHasseDet
  let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) R) :=
    fun s t ↦ rothMvHasse (u ⟨s.1, s.2⟩ + v ⟨t.1, t.2⟩) P
  change rothMvVanishesBelow M.det x r _
  rw [M.det_apply]
  apply MvPolynomial.RothMvVanishesBelowSum.All_RothMvVanishesBelow
  intro σ _
  have hentry : ∀ s : Fin k,
      rothMvVanishesBelow (rothMvHasse (u ⟨(σ s).1, (σ s).2⟩ + v ⟨s.1, s.2⟩) P) x r
        (max 0 (T - ρ - rothMvWeight r (v ⟨s.1, s.2⟩))) := by
    intro s
    apply MvPolynomial.RothMvVanishesBelow.Le (RothMvVanishesBelow_Max
      (MvPolynomial.RothMvVanishesBelow.Le_0 (rothMvHasse (u ⟨(σ s).1, (σ s).2⟩ + v ⟨s.1, s.2⟩) P) x r (le_refl 0))
      (MvPolynomial.RothMvVanishesBelowRothMvHasse.RothMvIndex hP (u ⟨(σ s).1, (σ s).2⟩ + v ⟨s.1, s.2⟩)))
    rw [Vector.RothMvWeight_Add.eq.Add_RothMvWeight.RothMvIndex]
    exact max_le_max le_rfl (by linarith [hu ⟨(σ s).1, (σ s).2⟩])
  have hprod := MvPolynomial.RothMvVanishesBelowProd.All_RothMvVanishesBelow
    (s := Finset.univ)
    (P := fun s : Fin k ↦ rothMvHasse (u ⟨(σ s).1, (σ s).2⟩ + v ⟨s.1, s.2⟩) P)
    (a := fun s ↦ max 0 (T - ρ - rothMvWeight r (v ⟨s.1, s.2⟩)))
    (fun s _ ↦ hentry s)
  obtain hsign | hsign := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa [M, hsign] using hprod
  · simpa [M, hsign] using RothMvVanishesBelowNeg hprod


-- created on 2026-10-21
-- updated on 2026-12-09
