module
public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.WeilChatelet.Part2
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.WeilChatelet
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.GaloisCohomology
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.WCGroupH1
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.SeparableClosure
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part9
public import Abbrev.Type.WeierstrassCurve.Type
public import Def.v1.Atlas.ArithmeticGeometry.code.WCGroupH1
public import Instance.v1.Atlas.ArithmeticGeometry.code.TateShafarevich
public import Abbrev.Type.EllipticCurveOver.Type
@[expose] public section


universe u

open NumberField GaloisCohomology

/-- The Galois cohomology group inherits its additive commutative group structure from the
underlying $H^1$ construction. -/
noncomputable instance GaloisCohomologyH1.instAddCommGroup (k : Type u) [Field k]
    (E : EllipticCurveOver k) : AddCommGroup (GaloisCohomologyH1 k E) :=
  inferInstance
