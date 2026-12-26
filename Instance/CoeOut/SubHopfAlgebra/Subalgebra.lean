module
public import Structure.v1.Atlas.TensorCategories.code.NicholsZoeller.Part2
@[expose] public section


section

variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] [QuasiHopfAlgebra k H]
    [FiniteDimensional k H] (K : SubQuasiHopfAlgebra k H)
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]

/-- Coerce a `SubHopfAlgebra` to its underlying `Subalgebra`. -/
instance SubHopfAlgebra.instCoe : CoeOut (SubHopfAlgebra k H) (Subalgebra k H) :=
  ⟨SubHopfAlgebra.toSubalgebra⟩

end
