module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Analysis.SpecialFunctions.JacobiThetaProduct
open MetaMathlibExt.QPochhammer
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[jacobiThetaProduct_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/JacobiThetaProduct.lean)
-/
@[path]
private lemma main
  {x q : ℂ}
-- given
  (hq : ‖q‖ < 1)
  (h0 : q ≠ 0) :
-- imply
  jacobiThetaProduct (q / x) q hq = jacobiThetaProduct x q hq := by
-- proof
  unfold jacobiThetaProduct
  rw [div_div_cancel₀ h0, mul_comm (qPochhammerInf (q / x) q hq) (qPochhammerInf x q hq)]


/--
[jacobiThetaProduct_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/JacobiThetaProduct.lean)
-/
public abbrev MetaMathlibExt.QPochhammer.jacobiThetaProduct_symm := @_root_.main


/--
[jacobiThetaProduct_zero_left](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/JacobiThetaProduct.lean)
-/
@[path]
private lemma jacobiThetaProduct_zero_left_path
  {q : ℂ}
-- given
  (hq : ‖q‖ < 1) :
-- imply
  jacobiThetaProduct 0 q hq = qPochhammerInf q q hq := by
-- proof
  simp [jacobiThetaProduct]


/--
[jacobiThetaProduct_zero_left](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/JacobiThetaProduct.lean)
-/
public abbrev MetaMathlibExt.QPochhammer.jacobiThetaProduct_zero_left := @_root_.jacobiThetaProduct_zero_left_path


/--
[jacobiThetaProduct_zero_right](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/JacobiThetaProduct.lean)
-/
@[path]
private lemma jacobiThetaProduct_zero_right_path
  {x : ℂ} :
-- imply
  jacobiThetaProduct x 0 (by simp) = qPochhammerInf x 0 (by simp) := by
-- proof
  simp [jacobiThetaProduct]


-- created on 2026-10-20
-- updated on 2026-12-30