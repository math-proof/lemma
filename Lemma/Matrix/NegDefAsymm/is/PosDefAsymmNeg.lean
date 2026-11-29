import Lemma.Matrix.PosDefAsymm.is.PosDefAdd_T
open scoped Matrix


/--
attribute generated:
- [path](?lemma=Matrix.NegDefAsymm.is.PosDefAsymmNeg)
- [mp](?lemma=Matrix.NegDefAsymm.is.PosDefAsymmNeg)
- [mpr](?lemma=Matrix.NegDefAsymm.is.PosDefAsymmNeg)
-/
@[path, mp, mpr]
private lemma main
  {α : Type*} [Fintype α]
-- given
  (A : Matrix α α ℝ) :
-- imply
  NegDefAsymm A ↔ PosDefAsymm (-A) := by
-- proof
  constructor
  case mp =>
    intro h
    exact h.nd
  case mpr =>
    intro h
    exact ⟨h⟩


-- created on 2026-09-19
