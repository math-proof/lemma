module
public import Instance.TopologicalSpace.ECurvePointsAlgClosure
@[expose] public section


section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- Confirmation that the topology on $E(\bar k)$ chosen above is the discrete topology. -/
instance instDiscreteTopologyECurvePointsAlgClosure (k : Type*) [Field k]
    (W : WeierstrassCurve k) :
    DiscreteTopology (ECurvePointsAlgClosure k W) := ⟨rfl⟩

end
