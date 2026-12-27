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
@[expose] public section
open CategoryTheory MonoidalCategory CategoryTheory.Limits


namespace CategoryTheory

universe v u
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
variable {C}
/-- Tensor-product compatibility for a coradical-style Loewy length: the filtration is a
"Hopf algebra filtration" in the sense of Corollary 1.31.5 if `loewyLength (X ⊗ Y)` is
controlled by the sum of the Loewy lengths of `X` and `Y`. -/
structure IsHopfAlgebraFiltration (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [HasZeroMorphisms C] [HasChevalleyProperty C]
    (LD : LoewyLengthData C) : Prop where
  filtration_tensor_compat :
    ∀ (X Y : C) (i j : ℕ),
      LD.loewyLength X ≤ i → LD.loewyLength Y ≤ j →
      LD.loewyLength (X ⊗ Y) ≤ i + j

end CategoryTheory
