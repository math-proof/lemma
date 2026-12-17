import Lemma.Complex.Eq.Eq_Im.Eq_Re
open Complex


/--
attribute generated:
- [path](?lemma=Complex.Eq_0.is.EqRe_0.EqIm_0)
- [comm](?lemma=Complex.Eq_0.is.EqRe_0.EqIm_0)
- [mp](?lemma=Complex.Eq_0.is.EqRe_0.EqIm_0)
- [mpr](?lemma=Complex.Eq_0.is.EqRe_0.EqIm_0)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (z : ℂ) :
-- imply
  z = 0 ↔ re z = 0 ∧ im z = 0 := by
-- proof
  constructor
  ·
    intro h
    simp [h]
  ·
    intro ⟨h_Re, h_Im⟩
    apply Eq.Eq_Im.Eq_Re <;>
    ·
      simp
      assumption


-- created on 2018-06-11
-- updated on 2026-12-17
