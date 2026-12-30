module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.SphericalBuilding.IsometryApartmentExchange
open IsometryBuilding
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[standardApartments_simplices_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/IsometryApartmentExchange.lean)
-/
@[path]
private lemma main
  [CommRing k]
  [AddCommGroup V]
  [Module k V]
  {B : LinearMap.BilinForm k V}
  {n : ℕ}
  {A₁ : Apartment B n}
  {A₂ : Apartment B n}
-- given
  (hA₁ : A₁ ∈ standardApartments B n)
  (hA₂ : A₂ ∈ standardApartments B n) :
-- imply
  A₁.simplices = A₂.simplices := by
-- proof
  apply IsometryBuilding.standardApartments_simplices_eq B n A₁ hA₁ A₂ hA₂


-- created on 2026-10-23
-- updated on 2026-12-30