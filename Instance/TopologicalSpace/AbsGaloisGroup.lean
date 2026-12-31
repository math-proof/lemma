module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.SeparableClosure
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part6
public import Abbrev.Type.Type
@[expose] public section


section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- The Krull topology on the absolute Galois group: open subgroups are stabilizers of finite
extensions. -/
noncomputable instance absGaloisGroupTopologicalSpace (k : Type*) [Field k] :
    TopologicalSpace (AbsGaloisGroup k) :=
  krullTopology k (AlgebraicClosure k)

end
