module
public import Instance.CoeSort.SubHopfAlgebra.Type
@[expose] public section


section

variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] [QuasiHopfAlgebra k H]
    [FiniteDimensional k H] (K : SubQuasiHopfAlgebra k H)
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
variable (K : SubHopfAlgebra k H)

/-- The base-field `k`-module structure on a sub-Hopf algebra `K`. -/
instance SubHopfAlgebra.instModuleBase : Module k K := inferInstance

end
