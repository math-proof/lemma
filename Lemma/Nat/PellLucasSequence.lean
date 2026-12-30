module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.PellLucasSequence
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[pellLucasSequence_succ_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PellLucasSequence.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  pellLucasSequence (n + 2) =
      2 * pellLucasSequence (n + 1) + pellLucasSequence n :=
-- proof
  rfl


/--
[pellLucasSequence_succ_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PellLucasSequence.lean)
-/
public abbrev MetaMathlibExt.pellLucasSequence_succ_succ := @_root_.main


/--
[pellLucasSequence_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PellLucasSequence.lean)
-/
@[path]
private lemma pellLucasSequence_zero_eq_path
  :
-- imply
  pellLucasSequence 0 = 1 := by
-- proof
  rfl


/--
[pellLucasSequence_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PellLucasSequence.lean)
-/
public abbrev pellLucasSequence_zero_eq := @_root_.pellLucasSequence_zero_eq_path

/--
[pellLucasSequence_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PellLucasSequence.lean)
-/
@[path]
private lemma pellLucasSequence_one_eq_path
  :
-- imply
  pellLucasSequence 1 = 1 := by
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-12-30