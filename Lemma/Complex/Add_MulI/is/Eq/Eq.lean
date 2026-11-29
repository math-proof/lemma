import Notation.Analysis.Complex.Complexes
import Initialize.Tactic.Attr.Basic
open Complex


/--
attribute generated:
- [path](?lemma=Complex.Add_MulI.is.Eq.Eq)
- [comm](?lemma=Complex.Add_MulI.is.Eq.Eq)
- [mp](?lemma=Complex.Add_MulI.is.Eq.Eq)
- [mpr](?lemma=Complex.Add_MulI.is.Eq.Eq)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (x y a b : ℝ) :
-- imply
  x + I * y = a + I * b ↔ x = a ∧ y = b := by
-- proof
  constructor
  ·
    intro h
    constructor
    ·
      simpa using congrArg re h
    ·
      simpa using congrArg im h
  ·
    intro ⟨hx, hy⟩
    rw [hx, hy]


-- created on 2018-06-03
-- updated on 2026-10-26
