module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProjectionTheory.code.MultiplicativeConvolution
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Nat Finset


/--
[mulConv_eq_arithmeticFunction_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/MultiplicativeConvolution.lean)
-/
@[path]
private lemma main
  {f g : ArithmeticFunction ℂ}
  {n : ℕ} :
-- imply
  mulConv (fun n => f n) (fun n => g n) n = (f * g) n := by
-- proof
  simp [mulConv, ArithmeticFunction.mul_apply]

/--
[mulConv_eq_arithmeticFunction_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/MultiplicativeConvolution.lean)
-/
public abbrev MultiplicativeConvolution.mulConv_eq_arithmeticFunction_mul := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-29
