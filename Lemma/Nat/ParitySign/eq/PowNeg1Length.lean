module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.CoxeterGroup.ParitySign
open CoxeterSystem
open List
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[paritySign_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ParitySign.lean)
-/
@[path]
private lemma main
  [Group W]
  {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}
  {w : W} :
-- imply
  cs.paritySign w = (-1 : ℤˣ) ^ cs.length w :=
-- proof
  rfl


/--
[paritySign_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ParitySign.lean)
-/
public abbrev CoxeterSystem.paritySign_eq := @_root_.main


/--
[neg_one_units_pow_eq_of_mod_two_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ParitySign.lean)
-/
@[path]
private lemma neg_one_units_pow_eq_of_mod_two_eq_eq_path
  {a b : ℕ}
-- given
  (h : a % 2 = b % 2) :
-- imply
  ((-1 : ℤˣ) ^ a) = ((-1 : ℤˣ) ^ b) := by
-- proof
  apply CoxeterSystem.neg_one_units_pow_eq_of_mod_two_eq h


-- created on 2026-10-24
-- updated on 2026-12-30