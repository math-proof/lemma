module

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/NicholsZoeller.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Abbrev.v1.Atlas.TensorCategories.code.QuasiBialgebra
public import Structure.v1.Atlas.TensorCategories.code.NicholsZoeller.Part2
public import Instance.CoeOut.SubHopfAlgebra.Subalgebra
public import Instance.CoeSort.SubHopfAlgebra.Type
public import Instance.Module.Type.Type
public import Instance.IsScalarTower.Type.Type.Type
public import Instance.Free.Type.Type
public import Instance.FiniteDimensional.Type.Type
public section
set_option maxHeartbeats 800000

universe u v


noncomputable section

section QuasiHopfFreenessInstance

variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] [QuasiHopfAlgebra k H]
    [FiniteDimensional k H] (K : SubQuasiHopfAlgebra k H)


/-- A sub-Hopf algebra of a finite-dimensional Hopf algebra satisfies the strong rank
condition. -/
class NicholsZoellerFreeness (k : Type u) (H : Type v)
    [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (K : SubHopfAlgebra k H) : Prop where
  free : Module.Free K H
  finite : Module.Finite K H
  finrank_dvd : Module.finrank k K ∣ Module.finrank k H

end QuasiHopfFreenessInstance
end
