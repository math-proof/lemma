import Mathlib.Analysis.SpecialFunctions.Exp
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Real.Le.is.Le.Exp)
- [mp](?lemma=Real.Le.Exp.of.Le)
- [mpr](?lemma=Real.Le.of.Le.Exp)
-/
@[path, mp, mpr]
private lemma main
  {x y : ℝ} :
-- imply
  x ≤ y ↔ Real.exp x ≤ Real.exp y :=
-- proof
  Real.exp_le_exp.symm


-- created on 2026-10-07
