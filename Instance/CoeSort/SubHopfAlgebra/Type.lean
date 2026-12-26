module
public import Structure.v1.Atlas.TensorCategories.code.NicholsZoeller.Part2
@[expose] public section


section

variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] [QuasiHopfAlgebra k H]
    [FiniteDimensional k H] (K : SubQuasiHopfAlgebra k H)
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]

/-- View a `SubHopfAlgebra` as a type via its underlying subalgebra. -/
instance SubHopfAlgebra.instSort : CoeSort (SubHopfAlgebra k H) (Type v) :=
  ⟨fun K => K.toSubalgebra⟩

end
