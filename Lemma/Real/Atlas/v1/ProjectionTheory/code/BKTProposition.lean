module
public import Notation.Algebra.Power
public import Initialize.Tactic.Attr.Basic
public import Mathlib
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Pointwise


/--
[card_sq_mul_card_sq_le_card_add_mul_addEnergy](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/BKTProposition.lean)
-/
@[path]
private lemma main
  [DecidableEq α]
  [Add α]
  {A B : Finset α} :
-- imply
  A.card² * B.card² ≤ (A + B).card * A.addEnergy B :=
-- proof
  Finset.le_card_add_mul_addEnergy A B

/--
[card_sq_mul_card_sq_le_card_add_mul_addEnergy](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/BKTProposition.lean)
-/
public abbrev BKTProof.card_sq_mul_card_sq_le_card_add_mul_addEnergy := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
