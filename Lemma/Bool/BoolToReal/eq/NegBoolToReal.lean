module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Lemma.Bool.EqMulBoolToRealS_1
open Finset BigOperators BooleanFourier
public section


/--
[boolToReal_not](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/FourierExpansion.lean)
-/
@[path]
private lemma main
  {b : Bool} :
-- imply
  boolToReal (!b) = -boolToReal b := by
-- proof
  cases b <;> simp [boolToReal]


lemma BooleanFourier.boolToReal_not
  {b : Bool} :
-- imply
  boolToReal (!b) = -boolToReal b := by
-- proof
  apply main


-- created on 2026-10-23
-- updated on 2026-11-29
