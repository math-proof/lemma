module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.AlgebraicGeometryI.code.GrothendieckRiemannRoch
open GRR
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[hirzebruch_riemann_roch](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GrothendieckRiemannRoch.lean)
-/
@[path]
private lemma main
  {X : HRRData}
  {α : X.K0X} :
-- imply
  (X.euler_char α : ℚ) = X.degree (X.chern_character α * X.todd_class) :=
-- proof
  X.hrr_formula α


-- created on 2026-10-23
-- updated on 2026-12-30