/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BeilinsonBernstein.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Data.Complex.Basic
public import Mathlib.RingTheory.Adjoin.Basic
public import Def.v1.Atlas.LieGroups.code.BeilinsonBernstein.Part3
public import Structure.BeilinsonBernstein.PartialFlagData.Type.LieRingGLie.LieAlgebraComplexGLie.IsSemisimpleComplexGLie.SmoothAlgVariety.CAlgebra.AbCat.AbCat.Obj_Obj.Obj_Obj
@[expose] public section
open CategoryTheory


namespace BeilinsonBernstein

universe u
structure TwistedDiffOps (X : SmoothAlgVariety.{u}) (WeightSpace : Type u) where
  weight : WeightSpace
  algebra : CAlgebra.{u}

end BeilinsonBernstein
