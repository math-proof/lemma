module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.LieGroups.code.DModules
open DModules
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[liftKaehlerDifferential_smul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/DModules.lean)
-/
@[path]
private lemma main
  {k : Type u}
  [CommRing k]
  {A : Type v}
  [CommRing A]
  [Algebra k A]
  {M : Type w}
  [AddCommGroup M]
  [Module k M]
  [Module A M]
  [IsScalarTower k A M]
  {f : A}
  {v : Derivation k A A} :
-- imply
  (f • v).liftKaehlerDifferential = f • v.liftKaehlerDifferential := by
-- proof
  apply DModules.liftKaehlerDifferential_smul f v


-- created on 2026-10-23
-- updated on 2026-12-30