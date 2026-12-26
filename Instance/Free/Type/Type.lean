module
public import Instance.CoeSort.SubHopfAlgebra.Type
@[expose] public section


section

variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] [QuasiHopfAlgebra k H]
    [FiniteDimensional k H] (K : SubQuasiHopfAlgebra k H)
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
variable (K : SubHopfAlgebra k H)

/-- A sub-Hopf algebra over a field is free as a module over the base field. -/
instance SubHopfAlgebra.instFreekK : Module.Free k K :=
  Module.Free.of_divisionRing k K

end
