import Lemma.Complex.Eq.of.Re.Im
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
    apply Eq.of.Re.Im <;>
    ·
      simp
      assumption


-- created on 2018-06-11
-- updated on 2026-08-18
