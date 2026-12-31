module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section15.Part2
@[expose] public section


namespace SphereInfty

/-- The infinite sphere $S^{\infty} = \mathbb{R}^{\infty} \cap S(\ell^2, 1)$:
unit vectors in $\ell^2$ with finite support. Proposition 15.5 asserts this
space is contractible. -/
abbrev Sphere := ↥(RInfty ∩ Metric.sphere (0 : l2) 1)

end SphereInfty
