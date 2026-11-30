module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary.Part3
public section


@[expose] public section

open MathlibExt.NumberTheory.RothAuxiliary


/--
[rothMvL1_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {m : ℕ} :
-- imply
  rothMvL1 (1 : MvPolynomial (Fin m) ℤ) = 1 := by
-- proof
  classical
  have hmono (i : RothMvIndex m) (c : ℤ) :
    rothMvL1 (MvPolynomial.monomial i c) = c.natAbs := by
    change rothFinsuppL1 (Finsupp.single i c) = c.natAbs
    if hc : c = 0 then
      simp [hc, rothFinsuppL1]
    else
      simp [rothFinsuppL1, hc]
  rw [show (1 : MvPolynomial (Fin m) ℤ) = MvPolynomial.monomial 0 1 by simp]
  rw [hmono]
  norm_num


-- updated on 2026-11-30
-- created on 2026-10-21
