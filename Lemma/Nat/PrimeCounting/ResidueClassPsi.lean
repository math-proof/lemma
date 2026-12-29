module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.PrimeCounting.ResidueClassPsi
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Chebyshev


/--
[psiResidueClass_of_lt_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimeCounting/ResidueClassPsi.lean)
-/
@[path]
private lemma main
  {q : ℕ}
  {a : ZMod q}
  {x : ℝ}
-- given
  (h_x : x < 1) :
-- imply
  psiResidueClass a x = 0 := by
-- proof
  simp [psiResidueClass, Nat.floor_eq_zero.mpr h_x]

/--
[psiResidueClass_of_lt_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimeCounting/ResidueClassPsi.lean)
-/
public abbrev Chebyshev.psiResidueClass_of_lt_one := @_root_.main


-- created on 2026-10-20
-- updated on 2026-12-29
