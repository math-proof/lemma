module
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Abbrev.v1.Atlas.TensorCategories.code.QuasiBialgebra
public import Class.v1.Atlas.TensorCategories.code.NicholsZoeller
public import Structure.SubHopfAlgebra.Subalgebra.All_ImpInS_ToSubalgebra
@[expose] public section


section

variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] [QuasiHopfAlgebra k H]
    [FiniteDimensional k H] (K : SubQuasiHopfAlgebra k H)
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]

/-- View a `SubHopfAlgebra` as a type via its underlying subalgebra. -/
instance SubHopfAlgebra.instSort : CoeSort (SubHopfAlgebra k H) (Type v) :=
  ⟨fun K => K.toSubalgebra⟩

end
