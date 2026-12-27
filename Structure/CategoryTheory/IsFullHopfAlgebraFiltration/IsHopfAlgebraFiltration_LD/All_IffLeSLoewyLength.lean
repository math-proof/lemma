/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/ChevalleyProperty.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.TensorCategories.code.SemisimpleMultitensor.Part6
public import Theorem.Category.Atlas.v1.TensorCategories.code.SemisimpleMultitensor
public import Def.v1.Atlas.TensorCategories.code.ChevalleyProperty.Part2
public import Structure.CategoryTheory.IsHopfAlgebraFiltration.All_Imp_ImpLeSLoewyLength
@[expose] public section
open CategoryTheory MonoidalCategory CategoryTheory.Limits


namespace CategoryTheory

universe v u
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
variable {C}
/-- A Hopf algebra filtration is "full" if it is also preserved by taking right duals,
matching `S(H_i) = H_i` in Corollary 1.31.5. -/
structure IsFullHopfAlgebraFiltration (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [HasZeroMorphisms C] [HasChevalleyProperty C]
    (LD : LoewyLengthData C) : Prop extends IsHopfAlgebraFiltration C LD where
  dual_preserves_filtration :
    ∀ (X : C) [HasRightDual X] (n : ℕ),
      LD.loewyLength X ≤ n ↔ LD.loewyLength (HasRightDual.rightDual (X := X)) ≤ n

end CategoryTheory
