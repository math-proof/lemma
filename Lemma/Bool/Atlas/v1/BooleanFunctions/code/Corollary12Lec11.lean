module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.BooleanFunctions.code.UGCHardness
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open UGCHardness


/--
[corollary_1_2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Corollary12Lec11.lean)
-/
@[path]
private lemma main
-- given
  (hUGC : UGC) :
-- imply
  ∀ ε : ℝ, ε > 0 → MaxCut.IsNPHardGapMaxCut (1 - ε) (MaxCut.goemansWilliamsonConstant + ε) :=
-- proof
  goemansWilliamson_optimal_assuming_ugc hUGC

/--
[corollary_1_2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Corollary12Lec11.lean)
-/
public abbrev UGCHardness.corollary_1_2 := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-29
