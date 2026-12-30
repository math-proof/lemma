module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.EllipticCurves.code.OrdinaryVolcanoStructure.Part2
open VolcanoStructure OrdinaryVolcanoStructure
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[conductor_at_level](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/OrdinaryVolcanoStructure.lean)
-/
@[path]
private lemma main
  {C : OrdinaryCurveData}
  {V : OrdinaryVolcano C}
  {v : V.kohelVolcano.volcano.V} :
-- imply
  V.kohelVolcano.conductor v = C.f₀ * C.ℓ ^ (V.kohelVolcano.volcano.level v : ℕ) :=
-- proof
  V.kohelVolcano.conductor_eq_level v


/--
[conductor_at_level](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/OrdinaryVolcanoStructure.lean)
-/
public abbrev OrdinaryVolcanoStructure.conductor_at_level := @_root_.main


/--
[surface_conductor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/OrdinaryVolcanoStructure.lean)
-/
@[path]
private lemma surface_conductor_path
  {C : OrdinaryCurveData}
  {V : OrdinaryVolcano C}
  {v : V.kohelVolcano.volcano.V}
-- given
  (hv : (V.kohelVolcano.volcano.level v : ℕ) = 0) :
-- imply
  V.kohelVolcano.conductor v = C.f₀ :=
-- proof
  VolcanoStructure.surface_conductor_eq V.kohelVolcano v hv


/--
[surface_conductor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/OrdinaryVolcanoStructure.lean)
-/
public abbrev OrdinaryVolcanoStructure.surface_conductor := @_root_.surface_conductor_path


/--
[floor_conductor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/OrdinaryVolcanoStructure.lean)
-/
@[path]
private lemma floor_conductor_path
  {C : OrdinaryCurveData}
  {V : OrdinaryVolcano C}
  {v : V.kohelVolcano.volcano.V}
-- given
  (hv : (V.kohelVolcano.volcano.level v : ℕ) = V.kohelVolcano.volcano.depth) :
-- imply
  V.kohelVolcano.conductor v = C.f₀ * C.ℓ ^ C.h := by
-- proof
  rw [main V v, hv, V.depth_eq_h]


/--
[floor_conductor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/OrdinaryVolcanoStructure.lean)
-/
public abbrev OrdinaryVolcanoStructure.floor_conductor := @_root_.floor_conductor_path


/--
[surface_degree_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/OrdinaryVolcanoStructure.lean)
-/
@[path]
private lemma surface_degree_eq_path
  {C : OrdinaryCurveData}
  {V : OrdinaryVolcano C} :
-- imply
  (V.kohelVolcano.volcano.surfaceDegree : ℤ) = 1 + jacobiSym C.D₀ C.ℓ :=
-- proof
  V.kohelVolcano.surface_degree_eq


-- created on 2026-10-23
-- updated on 2026-12-30