module
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.AlgebraicGeometryI.code.Cor21Genus1Group
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isSmooth_Genus1_of_isElliptic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Cor21Genus1Group.lean)
-/
@[path]
private lemma main
  [Field F]
  {W : WeierstrassCurve.Affine F} [W.IsElliptic] :
-- imply
  IsSmooth_Genus1 W :=
-- proof
  ⟨inferInstance, rfl⟩

/--
[isSmooth_Genus1_of_isElliptic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Cor21Genus1Group.lean)
-/
public abbrev isSmooth_Genus1_of_isElliptic := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
