module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.NumberTheoryI.code.ArithmeticFunctions.Part4
public import Lemma.Nat.Atlas.v1.NumberTheoryI.code.ArithmeticFunctions
open DirichletCharacter MulChar
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[lem_18_12](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Lem1812.lean)
-/
@[path]
private lemma main
  {m : ℕ}
  [NeZero m]
  {χ : DirichletCharacter ℂ m} :
-- imply
  ∑ n : ZMod m, χ n ≠ 0 ↔ χ = 1 := by
-- proof
  constructor
  · intro h
    by_contra hχ
    exact h (MulChar.sum_eq_zero_of_ne_one hχ)
  · intro h
    subst h
    classical
    rw [MulChar.sum_one_eq_card_units]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero


/--
[lem_18_12](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Lem1812.lean)
-/
public abbrev Nat.Atlas.v1.NumberTheoryI.code.Lem1812.lem_18_12 := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-29
