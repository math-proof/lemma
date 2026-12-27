/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/NicholsZoeller.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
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
public import Class.NicholsZoellerFreeness.Type.Type.Field.Ring.HopfAlgebra.FiniteDimensional.SubHopfAlgebra
set_option maxHeartbeats 800000

public section

universe u v


noncomputable section

section QuasiHopfFreenessInstance

variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] [QuasiHopfAlgebra k H]
  [FiniteDimensional k H] (K : SubQuasiHopfAlgebra k H)


section NicholsZoellerHelpers

variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] (K : SubHopfAlgebra k H) [NicholsZoellerFreeness k H K]

/-- Extract Nichols-Zoeller freeness from the `NicholsZoellerFreeness` bundle. -/
theorem NicholsZoeller.free : Module.Free K H :=
  NicholsZoellerFreeness.free

/-- Extract module-finiteness from the `NicholsZoellerFreeness` bundle. -/
theorem NicholsZoeller.finite : Module.Finite K H :=
  NicholsZoellerFreeness.finite

/-- Extract dimension divisibility from the `NicholsZoellerFreeness` bundle. -/
theorem NicholsZoeller.finrank_dvd :
  Module.finrank k K ∣ Module.finrank k H :=
  NicholsZoellerFreeness.finrank_dvd

end NicholsZoellerHelpers
end QuasiHopfFreenessInstance
end
