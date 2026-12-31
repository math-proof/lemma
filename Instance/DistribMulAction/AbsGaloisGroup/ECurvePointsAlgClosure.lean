module
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part8
public import Abbrev.Type.Type
@[expose] public section


section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- Promote the Galois `DistribMulAction` on $E(\bar k)$ to an `instance`. -/
noncomputable instance instDistribMulActionGaloisOnECurvePoints (k : Type*) [Field k]
    (W : WeierstrassCurve k) :
    DistribMulAction (AbsGaloisGroup k) (ECurvePointsAlgClosure k W) :=
  galoisDistribMulAction k W

end
