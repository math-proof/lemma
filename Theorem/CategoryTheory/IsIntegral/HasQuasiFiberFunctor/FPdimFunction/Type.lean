/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import Def.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part4
public import Def.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part7

public section

namespace CategoryTheory

/-- If `C` admits a quasi-fiber functor, then every FP-dimension function on `C` is
integral (EGNO Theorem 1.45). -/
theorem hasQuasiFiberFunctor_imp_integral
  (k : Type w) [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [EnoughProjectives C] [Linear k C] [RigidCategory C]
  (d : FPdimFunction (C := C))
  (h : HasQuasiFiberFunctor k C) :
  d.IsIntegral := by sorry

end CategoryTheory
