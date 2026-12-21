module
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
public import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
public import Theorem.GetElem.EqGet.Fin.FunctionFin
public import Lemma.MvPolynomial.EqRothMvHasse.LtGet
public import Lemma.Fin.CoeffRothTranslateM.eq.EvalRothMvHasse
open MathlibExt.NumberTheory.RothAuxiliary Fin Set


/--
attribute generated:
- [path](?lemma=Fin.RothDegreeBoundOver_RothTranslate)

[rothDegreeBoundOver_translate](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {m : ℕ}
  {P : MvPolynomial (Fin m) R} {r : Fin m → ℕ}
-- given
  (hP : rothDegreeBoundOver P r)
  (x : Fin m → R) :
-- imply
  rothDegreeBoundOver (rothTranslate m x P) r := by
-- proof
  intro i hi h
  by_contra hri
  have hgt : r[h] < i h := Nat.lt_of_not_ge hri
  have hzero : rothMvHasse i P = 0 := MvPolynomial.EqRothMvHasse.LtGet hP hgt
  have hcoeff := MvPolynomial.mem_support_iff.mp hi
  rw [CoeffRothTranslateM.eq.EvalRothMvHasse, hzero, map_zero] at hcoeff
  exact hcoeff rfl


-- created on 2026-10-21
-- updated on 2026-12-09
