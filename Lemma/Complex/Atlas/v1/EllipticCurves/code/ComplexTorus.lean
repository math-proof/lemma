module
public import Def.v1.Atlas.EllipticCurves.code.ComplexTorus
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Complex ComplexLattice ComplexTorus


/--
[proj_eq_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ComplexTorus.lean)
-/
@[path]
private lemma main
  {L : ComplexLattice}
  {z w : ℂ} :
-- imply
  proj L z = proj L w ↔ ∃ v ∈ L.toAddSubgroup, z + v = w :=
-- proof
  QuotientAddGroup.mk'_eq_mk' L.toAddSubgroup

/--
[proj_eq_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ComplexTorus.lean)
-/
public abbrev ComplexTorus.proj_eq_iff := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-29
