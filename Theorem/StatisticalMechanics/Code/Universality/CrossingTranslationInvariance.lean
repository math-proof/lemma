module
import all Def.StatisticalMechanics.Code.Universality.CrossingTranslationInvariance
public import Theorem.StatisticalMechanics.Code.Universality.RSWAspectInduction
public import Theorem.StatisticalMechanics.Code.Universality.RSWBxpAssembly.Part2
public import Def.StatisticalMechanics.Code.Universality.CrossingTranslationInvariance
open Set MeasureTheory SimpleGraph
open scoped ENNReal NNReal


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/CrossingTranslationInvariance.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Universality

open StatMech.Lattice

open StatMech.RSW.Box

open StatMech.RSW.Strip


@[simp] theorem sym2Congr_apply {α β : Type*} (e : α ≃ β) (x : Sym2 α) :
    sym2Congr e x = Sym2.map e x := by
  unfold sym2Congr
  rfl


end Universality
end StatMech
