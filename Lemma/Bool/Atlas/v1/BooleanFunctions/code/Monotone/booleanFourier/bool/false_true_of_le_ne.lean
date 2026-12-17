module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.BooleanFunctions.code.FourierExpansion
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open BooleanFourier


/--
[Bool.false_true_of_le_ne](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Monotone.lean)
-/
@[path]
private lemma main
  {a b : Bool}
-- given
  (h : a ≤ b)
  (h' : a ≠ b) :
-- imply
  a = false ∧ b = true := by
-- proof
  cases a <;> cases b <;> simp [Bool.le_iff_imp] at h h' ⊢


public abbrev BooleanFourier.Bool.false_true_of_le_ne
  {a b : Bool}
-- given
  (h : a ≤ b)
  (h' : a ≠ b) :
-- imply
  a = false ∧ b = true :=
-- proof
  main h h'


-- created on 2026-10-23
-- updated on 2026-12-16
