module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.LocalIntersectionMultiplicity
open MvPolynomial Module LocalIntersection
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[mulByXOp_mul_mulByYOp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LocalIntersectionMultiplicity.lean)
-/
@[path]
private lemma main
  {k : Type*}
  [Field k]
  {f g : MvPolynomial (Fin 2) k} :
-- imply
  mulByXOp k f g * mulByYOp k f g = mulByYOp k f g * mulByXOp k f g := by
-- proof
  unfold mulByXOp mulByYOp
  simp only [← map_mul (Algebra.lmul k _)]
  exact congr_arg _ (mul_comm _ _)


/--
[mulByXOp_mul_mulByYOp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LocalIntersectionMultiplicity.lean)
-/
public abbrev LocalIntersection.mulByXOp_mul_mulByYOp := @_root_.main



/--
[localIntersectionMultiplicity_eq_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LocalIntersectionMultiplicity.lean)
-/
@[path]
private lemma localIntersectionMultiplicity_eq_finrank_path
  {k : Type*}
  [Field k]
  {f g : MvPolynomial (Fin 2) k}
  {a b : k} :
-- imply
  localIntersectionMultiplicity k f g a b = finrank k ↥((mulByXOp k f g).maxGenEigenspace a ⊓ (mulByYOp k f g).maxGenEigenspace b) := by
-- proof
  rfl


-- created on 2026-10-23
-- updated on 2026-12-30