import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.FLTPrelim_Modularity
import Def.WeierstrassCurve_VariableChangePointEquiv
open WeierstrassCurve


/--
[FLT_ModelTransfer_card_eq_of_variableChange_smul_eq](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_FLT_ModelTransfer_card_eq_of_variableChange_smul_eq.lean)
-/
@[path]
private lemma main
  [Field K] [DecidableEq K]
  {X Y : WeierstrassCurve K}
  {E : WeierstrassCurve.VariableChange K}
-- given
  (h : E • X = Y) :
-- imply
  Y.card = X.card :=
-- proof
  Nat.card_congr (WeierstrassCurve.Affine.Point.equivOfVariableChangeEq h)


-- created on 2026-10-24
-- updated on 2026-12-22
