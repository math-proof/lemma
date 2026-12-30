/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Corollary_1_22_6.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Theorem.v1.Atlas.TensorCategories.code.HopfAlgebra.Part3
public import Theorem.Category.Atlas.v1.TensorCategories.code.HopfAlgebra
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.RepresentationTheory.FDRep
public import Def.v1.Atlas.TensorCategories.code.Corollary_1_22_6
@[expose] public section

open CategoryTheory Coalgebra HopfAlgebra LinearMap
open scoped TensorProduct

universe u v


section DualActionAlgebraic

variable {k : Type u} [CommSemiring k] {H : Type v} [Semiring H] [HopfAlgebra k H]

variable {V : Type v} [AddCommGroup V] [Module k V] [Module H V] [SMulCommClass k H V]

/-- Corollary 1.22.6 (EGNO, part (i)): the category `Rep(H)` of `H`-modules over a Hopf
algebra `H` admits right duals: for any object `X`, the right dual `X*` is the usual dual
space with action `ρ_{X*}(a) = ρ_X(S(a))*`. -/
@[reducible]
noncomputable instance corollary_1_22_6_right_rigid_group
  (k G : Type u) [Field k] [Group G] :
  RightRigidCategory (FDRep k G) :=
  inferInstance

/-- Instance specialization of Corollary 1.22.6 (ii) to the group case: `FDRep(k, G)` is
rigid. -/
noncomputable instance corollary_1_22_6_rigid_group
  (k G : Type u) [Field k] [Group G] :
  RigidCategory (FDRep k G) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

end DualActionAlgebraic
