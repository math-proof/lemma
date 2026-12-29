module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.SeparableClosure
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part7
public import Instance.AddCommGroup.ECurvePointsAlgClosure
public import Instance.DiscreteTopology.ECurvePointsAlgClosure
@[expose] public section


section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- Negation on $E(\bar k)$ is continuous (vacuously, in the discrete topology). -/
instance instContinuousNegECurvePointsAlgClosure (k : Type*) [Field k]
    (W : WeierstrassCurve k) :
    ContinuousNeg (ECurvePointsAlgClosure k W) where
  continuous_neg := continuous_of_discreteTopology

end
