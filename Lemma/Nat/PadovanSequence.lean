module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.PadovanSequence
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[shiftedPadovanSequence_add_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PadovanSequence.lean)
-/
@[path]
private lemma main
  {n : Nat} :
-- imply
  shiftedPadovanSequence (n + 3) =
      shiftedPadovanSequence (n + 1) + shiftedPadovanSequence n :=
-- proof
  rfl


/--
[shiftedPadovanSequence_add_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PadovanSequence.lean)
-/
public abbrev MetaMathlibExt.shiftedPadovanSequence_add_three := @_root_.main


/--
[shiftedPadovanSequence_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PadovanSequence.lean)
-/
@[path]
private lemma shiftedPadovanSequence_zero_eq_path
  :
-- imply
  shiftedPadovanSequence 0 = 1 := by
-- proof
  rfl


/--
[shiftedPadovanSequence_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PadovanSequence.lean)
-/
public abbrev shiftedPadovanSequence_zero_eq := @_root_.shiftedPadovanSequence_zero_eq_path

/--
[shiftedPadovanSequence_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PadovanSequence.lean)
-/
@[path]
private lemma shiftedPadovanSequence_one_eq_path
  :
-- imply
  shiftedPadovanSequence 1 = 0 := by
-- proof
  rfl


/--
[shiftedPadovanSequence_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PadovanSequence.lean)
-/
public abbrev shiftedPadovanSequence_one_eq := @_root_.shiftedPadovanSequence_one_eq_path

/--
[shiftedPadovanSequence_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PadovanSequence.lean)
-/
@[path]
private lemma shiftedPadovanSequence_two_eq_path
  :
-- imply
  shiftedPadovanSequence 2 = 1 := by
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-12-30