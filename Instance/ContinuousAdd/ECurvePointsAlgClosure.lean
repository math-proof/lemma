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

/-- Addition on $E(\bar k)$ is continuous (vacuously, since the topology is discrete). -/
instance instContinuousAddECurvePointsAlgClosure (k : Type*) [Field k]
    (W : WeierstrassCurve k) :
    ContinuousAdd (ECurvePointsAlgClosure k W) where
  continuous_add := continuous_of_discreteTopology

end
