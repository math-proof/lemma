module
public import Initialize.Tactic.Attr.Basic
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
public section


/--
[SubQuasiHopfAlgebra.module_finite_KH](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/NicholsZoeller.lean)
-/
@[path]
private lemma subQuasiHopfAlgebra_module_finite_KH
  {H : Type v} [Ring H]
  {k : Type u} [Field k] [Algebra k H] [QuasiHopfAlgebra k H] [FiniteDimensional k H]
  {K : SubQuasiHopfAlgebra k H} :
-- imply
  Module.Finite K H :=
-- proof
  Module.Finite.of_restrictScalars_finite k K H

/- The dimension of a sub-quasi-Hopf algebra divides the dimension of the ambient
quasi-Hopf algebra, derived from freeness via Nichols-Zoeller. -/

/--
[QuasiHopfFreeness.free'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/NicholsZoeller.lean)
-/
@[path]
private lemma quasiHopfFreeness_free
  {H : Type v} [Ring H]
  {k : Type u} [Field k] [Algebra k H] [QuasiHopfAlgebra k H] [FiniteDimensional k H]
  {K : SubQuasiHopfAlgebra k H}
-- given
  (h : QuasiHopfFreeness k H K) :
-- imply
  Module.Free K H :=
-- proof
  h.free

/--
[QuasiHopfFreeness.finite'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/NicholsZoeller.lean)
-/
@[path]
private lemma quasiHopfFreeness_finite
  {H : Type v} [Ring H]
  {k : Type u} [Field k] [Algebra k H] [QuasiHopfAlgebra k H] [FiniteDimensional k H]
  {K : SubQuasiHopfAlgebra k H}
-- given
  (h : QuasiHopfFreeness k H K) :
-- imply
  Module.Finite K H :=
-- proof
  h.finite

/--
[QuasiHopfFreeness.finrank_dvd'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/NicholsZoeller.lean)
-/
@[path]
private lemma quasiHopfFreeness_finrank_dvd
  {H : Type v} [Ring H]
  {k : Type u} [Field k] [Algebra k H] [QuasiHopfAlgebra k H] [FiniteDimensional k H]
  {K : SubQuasiHopfAlgebra k H}
-- given
  (h : QuasiHopfFreeness k H K) :
-- imply
  Module.finrank k K ∣ Module.finrank k H :=
-- proof
  h.finrank_dvd

/- The dimension of a sub-quasi-Hopf algebra is at most the dimension of the ambient
quasi-Hopf algebra. -/

/--
[SubHopfAlgebra.module_finite_KH](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/NicholsZoeller.lean)
-/
@[path]
private lemma subHopfAlgebra_module_finite_KH
  {H : Type v} [Ring H]
  {k : Type u} [Field k] [HopfAlgebra k H] [FiniteDimensional k H]
  {K : SubHopfAlgebra k H} :
-- imply
  Module.Finite K H :=
-- proof
  Module.Finite.of_restrictScalars_finite k K H

/- If `H` is free over a sub-Hopf algebra `K`, then `dim_k K` divides `dim_k H`. -/

/--
[NicholsZoeller.finrank_eq_mul_div](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/NicholsZoeller.lean)
-/
@[path]
private lemma nicholsZoeller_finrank_eq_mul_div
  {H : Type v} [Ring H]
  {k : Type u} [Field k] [HopfAlgebra k H] [FiniteDimensional k H]
  {K : SubHopfAlgebra k H}
-- given
  (h : NicholsZoellerFreeness k H K) :
-- imply
  Module.finrank k H = Module.finrank k K * (Module.finrank k H / Module.finrank k K) :=
-- proof
  Nat.eq_mul_of_div_eq_right h.finrank_dvd rfl

/--
[NicholsZoeller.free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/NicholsZoeller.lean)
-/
@[path]
private lemma free_eq
  {H : Type v} [Ring H]
  {k : Type u} [Field k] [HopfAlgebra k H] [FiniteDimensional k H]
  {K : SubHopfAlgebra k H}
-- given
  (h : NicholsZoellerFreeness k H K) :
-- imply
  Module.Free K H :=
-- proof
  h.free

/--
[NicholsZoeller.finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/NicholsZoeller.lean)
-/
@[path]
private lemma finite_eq
  {H : Type v} [Ring H]
  {k : Type u} [Field k] [HopfAlgebra k H] [FiniteDimensional k H]
  {K : SubHopfAlgebra k H}
-- given
  (h : NicholsZoellerFreeness k H K) :
-- imply
  Module.Finite K H :=
-- proof
  h.finite

/--
[NicholsZoeller.finrank_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/NicholsZoeller.lean)
-/
@[path]
private lemma finrank_dvd_eq
  {H : Type v} [Ring H]
  {k : Type u} [Field k] [HopfAlgebra k H] [FiniteDimensional k H]
  {K : SubHopfAlgebra k H}
-- given
  (h : NicholsZoellerFreeness k H K) :
-- imply
  Module.finrank k K ∣ Module.finrank k H :=
-- proof
  h.finrank_dvd


-- created on 2026-10-23
