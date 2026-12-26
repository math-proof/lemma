module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open AlgebraicGeometry CategoryTheory


/--
[tilde_isQuasicoherent_cor16](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TildeQuasicoherent.lean)
-/
@[path]
private lemma main
  {R : CommRingCat.{u}}
  {M : ModuleCat.{u} R} :
-- imply
  (tilde M).IsQuasicoherent :=
-- proof
  inferInstance

/--
[tilde_isQuasicoherent_cor16](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TildeQuasicoherent.lean)
-/
public abbrev tilde_isQuasicoherent_cor16 := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
