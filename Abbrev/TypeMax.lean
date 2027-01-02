module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Def.v1.Atlas.TensorCategories.code.ZPlusModules
public import Structure.ZPlusModule.Function_Function_Function_Nat.All_EqSum_Act.All_EqSumS_Mul_Act
public import Structure.v1.Atlas.TensorCategories.code.QuasiTensorFunctor
@[expose] public section


/-- Alias for Definition 2.8.1 of Etingof–Gelaki–Nikshych–Ostrik: a `ℤ_+`-module
over a `ℤ_+`-ring is what `ZPlusModule` formalizes. -/
abbrev Definition_2_8_1 := @ZPlusModule

open TensorCategories in
/-- Reference abbreviation for Definition 1.14.1: a quasi-tensor functor. -/
abbrev Definition_1_14_1_QuasiTensorFunctor := @QuasiTensorFunctor

open TensorCategories in
/-- Reference abbreviation for Definition 1.14.1: a tensor functor. -/
abbrev Definition_1_14_1_TensorFunctor := @TensorFunctor

open TensorCategories in
/-- Reference abbreviation for Definition 1.14.1. -/
abbrev Definition_1_14_1 := @QuasiTensorFunctor
