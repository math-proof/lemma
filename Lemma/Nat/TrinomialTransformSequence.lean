module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.TrinomialTransformSequence
open scoped BigOperators
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[trinomialTransformSequence_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/TrinomialTransformSequence.lean)
-/
@[path]
private lemma main
  [Semiring R]
  {a : ℕ → R} :
-- imply
  trinomialTransformSequence a 0 = a 0 := by
-- proof
  simp [trinomialTransformSequence, trinomialCoefficient, Polynomial.coeff_one]


/--
[trinomialTransformSequence_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/TrinomialTransformSequence.lean)
-/
public abbrev MetaMathlibExt.trinomialTransformSequence_zero := @_root_.main


/--
[trinomialTransformSequence_zero_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/TrinomialTransformSequence.lean)
-/
@[path]
private lemma trinomialTransformSequence_zero_apply_path
  [Semiring R]
  {n : ℕ} :
-- imply
  trinomialTransformSequence (fun _ => (0 : R)) n = 0 := by
-- proof
  simp [trinomialTransformSequence]


-- created on 2026-10-20
-- updated on 2026-12-30