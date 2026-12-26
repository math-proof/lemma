module
public import Instance.CoeSort.SubHopfAlgebra.Type
@[expose] public section


section

variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] [QuasiHopfAlgebra k H]
    [FiniteDimensional k H] (K : SubQuasiHopfAlgebra k H)
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
variable (K : SubHopfAlgebra k H)

/-- Scalar tower `k → K → H` for a sub-Hopf algebra `K ⊆ H`. -/
instance SubHopfAlgebra.instSTH : IsScalarTower k K H :=
  Subalgebra.isScalarTower_mid K.toSubalgebra

end
