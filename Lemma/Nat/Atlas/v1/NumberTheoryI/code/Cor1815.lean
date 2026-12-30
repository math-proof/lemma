module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.Atlas.v1.NumberTheoryI.code.Lem1812
open DirichletCharacter MulChar
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[cor_18_15](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Cor1815.lean)
-/
@[path]
private lemma main
  {m : ℕ}
  [NeZero m]
  {χ : DirichletCharacter ℂ m} :
-- imply
  ∑ n : ZMod m, χ n ≠ 0 ↔ χ.conductor = 1 := by
-- proof
  rw [Nat.Atlas.v1.NumberTheoryI.code.Lem1812.lem_18_12,
    DirichletCharacter.eq_one_iff_conductor_eq_one]


/--
[cor_18_15](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Cor1815.lean)
-/
public abbrev Nat.Atlas.v1.NumberTheoryI.code.Cor1815.cor_18_15 := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-29
