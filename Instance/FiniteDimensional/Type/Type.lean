module
public import Instance.CoeSort.SubHopfAlgebra.Type
@[expose] public section


section

variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] [QuasiHopfAlgebra k H]
    [FiniteDimensional k H] (K : SubQuasiHopfAlgebra k H)
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
variable (K : SubHopfAlgebra k H)
variable [FiniteDimensional k H]

/-- A sub-Hopf algebra of a finite-dimensional Hopf algebra is itself finite-dimensional. -/
instance SubHopfAlgebra.instFinDim : FiniteDimensional k K :=
  FiniteDimensional.finiteDimensional_submodule K.toSubalgebra.toSubmodule

end
