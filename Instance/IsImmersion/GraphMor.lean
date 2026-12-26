module
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.GraphMorphism
@[expose] public section


namespace AlgebraicGeometry.Scheme

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
/-- The graph morphism is always an immersion. -/
instance isImmersion_graphMor : IsImmersion (graphMor f) :=
  MorphismProperty.of_isPullback (isPullback_graphMor f) inferInstance

end

end AlgebraicGeometry.Scheme
