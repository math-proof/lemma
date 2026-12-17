module
public import Lemma.Bool.Atlas.v1.BooleanFunctions.code.Monotone.booleanFourier.bool.false_true_of_le_ne
public import Def.v1.Atlas.BooleanFunctions.code.Influence
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open BooleanFourier Bool


/--
[flipCoord_flipCoord](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Monotone.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {x : Fin n → Bool}
  {i : Fin n} :
-- imply
  flipCoord (flipCoord x i) i = x := by
-- proof
  ext j; simp only [flipCoord, Function.update]; split_ifs with h
  ·
    subst h
    simp
  · rfl


public abbrev BooleanFourier.flipCoord_flipCoord
  {n : ℕ}
  {x : Fin n → Bool}
  {i : Fin n} :
-- imply
  flipCoord (flipCoord x i) i = x := by
-- proof
  apply main


-- created on 2026-10-23
-- updated on 2026-12-16
