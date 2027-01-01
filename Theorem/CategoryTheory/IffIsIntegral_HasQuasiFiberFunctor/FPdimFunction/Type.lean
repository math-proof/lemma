/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import Theorem.CategoryTheory.IsIntegral.HasQuasiFiberFunctor.FPdimFunction.Type
public import Theorem.CategoryTheory.HasQuasiFiberFunctor.IsIntegral.FPdimFunction.Type

public section

namespace CategoryTheory

/-- Integrality of the FP-dimension function is equivalent to the existence of a
quasi-fiber functor. -/
theorem integral_iff_hasQuasiFiberFunctor
  (k : Type w) [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [EnoughProjectives C] [Linear k C] [RigidCategory C]
  (d : FPdimFunction (C := C)) :
  d.IsIntegral ↔ HasQuasiFiberFunctor k C :=
  ⟨integral_imp_hasQuasiFiberFunctor k d, hasQuasiFiberFunctor_imp_integral k d⟩

end CategoryTheory
