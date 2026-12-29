module
import all Def.StatisticalMechanics.Code.Inequalities.Reimer2000Close
import all Def.StatisticalMechanics.Code.Inequalities.Reimer2000Close.Part2
public import Theorem.StatisticalMechanics.Code.Inequalities.ReimerPairWitnessClose.Part4
public import Def.StatisticalMechanics.Code.Inequalities.Reimer2000Close.Part2
open Finset MeasureTheory
open scoped NNReal FinsetFamily


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Inequalities/Reimer2000Close.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

open ConfigSpace

variable {α : Type*} [Fintype α] [DecidableEq α]


omit [Fintype α] [DecidableEq α] in
@[simp] lemma swapPair_fst (σ : ConfigSpace α × ConfigSpace α → (α → Bool))
    (p : ConfigSpace α × ConfigSpace α) : (swapPair σ p).1 = swapGlue (σ p) p.1 p.2 := by rfl

omit [Fintype α] [DecidableEq α] in
@[simp] lemma swapPair_snd (σ : ConfigSpace α × ConfigSpace α → (α → Bool))
    (p : ConfigSpace α × ConfigSpace α) : (swapPair σ p).2 = swapGlue (σ p) p.2 p.1 := by rfl


end StatMech
