module
public import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.BooleanFunctions.code.FourierExpansion
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open BooleanFourier Bool


/--
[chi_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Monotone.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {i : Fin n}
  {x : Fin n → Bool} :
-- imply
  chi {i} x = boolToReal x[i] := by
-- proof
  simp [chi]


public abbrev BooleanFourier.chi_singleton
  {n : ℕ}
  {i : Fin n}
  {x : Fin n → Bool} :
-- imply
  chi {i} x = boolToReal x[i] := by
-- proof
  apply main


-- created on 2026-10-23
-- updated on 2026-12-16
