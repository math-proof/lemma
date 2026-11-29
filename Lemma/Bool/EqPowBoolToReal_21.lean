module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Lemma.Finset.BoolToReal.eq.Neg1
open Finset BigOperators BooleanFourier
public section


/--
[boolToReal_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/FourierExpansion.lean)
-/
@[path]
private lemma main
  {b : Bool} :
-- imply
  boolToReal b ^ 2 = 1 := by
-- proof
  cases b <;> simp [boolToReal]


lemma BooleanFourier.boolToReal_sq
  {b : Bool} :
-- imply
  boolToReal b ^ 2 = 1 := by
-- proof
  apply main


-- created on 2026-10-23
-- updated on 2026-11-29
