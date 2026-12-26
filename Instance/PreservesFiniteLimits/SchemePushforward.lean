module
public import Def.v1.Atlas.AlgebraicGeometryI.code.PushforwardExactness
@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat


namespace PushforwardExactness

/-- Sheaf-level pushforward is left exact: as a right adjoint, it preserves finite
limits. -/
noncomputable instance pushforward_leftExact {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (schemePushforward f) := by
  have := (schemePullbackPushforwardAdjunction f).rightAdjoint_preservesLimits
  infer_instance

end PushforwardExactness
