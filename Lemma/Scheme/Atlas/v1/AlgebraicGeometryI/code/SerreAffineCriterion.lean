module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.v1.Atlas.AlgebraicGeometryI.code.QCohEquivalenceProof
public import Lemma.Scheme.Atlas.v1.AlgebraicGeometryI.code.QCohEquivalenceProof
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[serre_localization_flat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreAffineCriterion.lean)
-/
@[path]
private lemma main
  {R : Type*}
  [CommRing R]
  {S : Submonoid R} :
-- imply
  Module.Flat R (Localization S) :=
-- proof
  IsLocalization.flat _ S
section GammaExact
end GammaExact

end SerreAffineCriterion


-- created on 2026-10-23
-- updated on 2026-12-30