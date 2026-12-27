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
public import Instance.CoeOut.SubHopfAlgebra.Subalgebra
public import Instance.CoeSort.SubHopfAlgebra.Type
public import Instance.Module.Type.Type
public import Instance.IsScalarTower.Type.Type.Type
public import Instance.Free.Type.Type
public import Instance.FiniteDimensional.Type.Type
@[expose] public section


/-- A sub-Hopf algebra of a finite-dimensional Hopf algebra satisfies the strong rank
condition. -/
class NicholsZoellerFreeness (k : Type u) (H : Type v)
    [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (K : SubHopfAlgebra k H) : Prop where
  free : Module.Free K H
  finite : Module.Finite K H
  finrank_dvd : Module.finrank k K ∣ Module.finrank k H
