module
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part7
@[expose] public section


section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- We endow $E(\bar k)$ with the discrete topology, which is appropriate for the topology on
the cocycle group. -/
noncomputable instance instTopologicalSpaceECurvePointsAlgClosure (k : Type*) [Field k]
    (W : WeierstrassCurve k) :
    TopologicalSpace (ECurvePointsAlgClosure k W) := ⊥

end
