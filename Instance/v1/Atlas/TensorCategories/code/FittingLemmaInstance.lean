/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FittingLemmaInstance.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Class.v1.Atlas.TensorCategories.code.FittingLemmaLocalEnd
public import Theorem.Category.Atlas.v1.TensorCategories.code.FittingLemmaLocalEnd
public import Theorem.Category.Atlas.v1.TensorCategories.code.FittingAlgebraLocalRing
public import Theorem.v1.Atlas.TensorCategories.code.FittingAlgebraLocalRing
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Theorem.v1.Atlas.TensorCategories.code.FittingLemmaInstance
@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

universe v u w


namespace CategoryTheory

section

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- In a `k`-linear abelian category with finite-dimensional Hom spaces, every
indecomposable object has a local endomorphism ring. This packages the categorical
Fitting lemma: combine `idem_trivial_of_indecomposable` with the algebraic statement
`isLocalRing_of_finiteDimensional_of_no_nontrivial_idempotents`. -/
noncomputable instance hasLocalEndOfIndecomposable_of_finiteDimensionalEnd
    [∀ (X Y : C), FiniteDimensional k (X ⟶ Y)] :
    FiniteAbelianCategory.HasLocalEndOfIndecomposable k C where
  isLocalRing_end_of_indecomposable P hP := by
    have : Nontrivial (End P) :=
      ⟨⟨0, 1, fun h => hP.1 ((IsZero.iff_id_eq_zero P).mpr (congrArg End.asHom h.symm))⟩⟩
    have hfd : FiniteDimensional k (End P) :=
      Module.Finite.equiv (End.linearEquiv (R := k) (X := P)).symm
    exact @isLocalRing_of_finiteDimensional_of_no_nontrivial_idempotents k _ (End P) _ _ _ hfd
      (fun e he => (idem_trivial_of_indecomposable hP e.asHom (congrArg End.asHom he)).imp
        (congrArg End.of) (congrArg End.of))

end
end CategoryTheory
