module
public import Abbrev.v1.Atlas.EllipticCurves.code.ProjectiveSpace
@[expose] public section


namespace ProjectiveSpace

/-- The projective plane $\mathbb{P}^2(k)$. -/
abbrev Plane (k : Type*) [Field k] : Type _ := Space 2 k

/-- The projective line $\mathbb{P}^1(k)$. -/
abbrev Line (k : Type*) [Field k] : Type _ := Space 1 k

end ProjectiveSpace
