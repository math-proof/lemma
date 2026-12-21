module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary
open MathlibExt.NumberTheory.RothAuxiliary


@[path]
private lemma main
  [CommSemiring R]
  {m : ℕ}
-- given
  (i : RothMvIndex m) :
-- imply
  rothMvHasse i (0 : MvPolynomial (Fin m) R) = 0 := by
-- proof
  simp [rothMvHasse]


-- created on 2026-10-21
-- updated on 2026-11-29
