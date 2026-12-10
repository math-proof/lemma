module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Prop30SmoothLocusDense
open AlgebraicGeometry IsLocalRing


/--
[Scheme.mem_smoothLocus'_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Prop30SmoothLocusDense.lean)
-/
@[path]
private lemma main
  {X : Scheme.{u}} [IsLocallyNoetherian X]
  {x : X} :
-- imply
  x ∈ Scheme.smoothLocus' X ↔ IsRegularLocalRing (X.presheaf.stalk x) :=
-- proof
  Iff.rfl
/- The smooth locus of a reduced irreducible scheme is open. -/


-- created on 2026-10-23
-- updated on 2026-12-10
