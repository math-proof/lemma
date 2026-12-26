module
public import Def.v1.Atlas.GeometryOfManifolds.code.BundleDFS
@[expose] public section


namespace SmoothSections

/-- The zero section of a vector bundle. -/
instance instZero {M : Type*} {V : M → Type*}
    [∀ x, Zero (V x)] : Zero (SmoothSections V) :=
  Pi.instZero

end SmoothSections
