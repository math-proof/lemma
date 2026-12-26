module
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.GraphMorphism
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry


namespace AlgebraicGeometry.Scheme

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- If `Y` is separated, the graph morphism is a closed immersion. -/
instance isClosedImmersion_graphMor [Y.IsSeparated] :
    IsClosedImmersion (graphMor f) :=
  MorphismProperty.of_isPullback (isPullback_graphMor f) inferInstance

end

end AlgebraicGeometry.Scheme
