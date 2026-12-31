module
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part9
public import Abbrev.Type.Type
@[expose] public section


section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- Promote `galoisContinuousSMul` to an `instance`. -/
noncomputable instance instContinuousSMulGaloisOnECurvePoints (k : Type*) [Field k]
    (W : WeierstrassCurve k) :
    ContinuousSMul (AbsGaloisGroup k) (ECurvePointsAlgClosure k W) :=
  galoisContinuousSMul k W

end
