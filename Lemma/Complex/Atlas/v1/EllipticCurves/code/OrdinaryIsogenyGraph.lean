module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.EllipticCurves.code.OrdinaryIsogenyGraph
open VolcanoStructure OrdinaryIsogenyGraph
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[crater_degree_eq_jacobi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/OrdinaryIsogenyGraph.lean)
-/
@[path]
private lemma main
  {C : OrdinaryIsogenyComponent}
  {K : KohelVolcano C}
  {v : K.volcano.V}
-- given
  (hv : K.volcano.isSurface v) :
-- imply
  (K.volcano.craterGraph.degree v : ℤ) = 1 + jacobiSym C.D₀ C.ℓ :=
-- proof
  crater_degree_eq_jacobiSym K v hv


/--
[crater_degree_eq_jacobi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/OrdinaryIsogenyGraph.lean)
-/
public abbrev OrdinaryIsogenyGraph.crater_degree_eq_jacobi := @_root_.main


/--
[surface_conductor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/OrdinaryIsogenyGraph.lean)
-/
@[path]
private lemma surface_conductor_path
  {C : OrdinaryIsogenyComponent}
  {K : KohelVolcano C}
  {v : K.volcano.V}
-- given
  (hv : (K.volcano.level v : ℕ) = 0) :
-- imply
  K.conductor v = C.f₀ :=
-- proof
  surface_conductor_eq K v hv


/--
[surface_conductor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/OrdinaryIsogenyGraph.lean)
-/
public abbrev OrdinaryIsogenyGraph.surface_conductor := @_root_.surface_conductor_path


/--
[floor_conductor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/OrdinaryIsogenyGraph.lean)
-/
@[path]
private lemma floor_conductor_path
  {C : OrdinaryIsogenyComponent}
  {K : KohelVolcano C}
  {v : K.volcano.V}
-- given
  (hv : (K.volcano.level v : ℕ) = K.volcano.depth) :
-- imply
  K.conductor v = C.f₀ * C.ℓ ^ K.volcano.depth :=
-- proof
  floor_conductor_eq K v hv


-- created on 2026-10-23
-- updated on 2026-12-30