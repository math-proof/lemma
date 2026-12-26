module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.DiscreteValuation
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isPrincipalIdealRing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/DiscreteValuation.lean)
-/
@[path]
private lemma main
  [Field F]
  {v : DiscreteValuation F} :
-- imply
  IsPrincipalIdealRing v.valuationSubring :=
-- proof
  Valuation.valuationSubring_isPrincipalIdealRing v.val

/--
[isPrincipalIdealRing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/DiscreteValuation.lean)
-/
public abbrev DiscreteValuation.isPrincipalIdealRing := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
