module
import all Def.StatisticalMechanics.Code.FK.IntegralDecayClose
public import Theorem.StatisticalMechanics.Code.FK.IntegralShiftDecay.Part2
public import Theorem.StatisticalMechanics.Code.FK.DensityFiniteToInfinite.Part2
public import Theorem.StatisticalMechanics.Code.FK.FKUniquenessClose
public import Def.StatisticalMechanics.Code.FK.IntegralDecayClose
open MeasureTheory Filter Topology BoundedContinuousFunction
open StatMech.ConfigSpace StatMech.Lattice


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/IntegralDecayClose.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace FK

open StatMech.IsingFK

variable {d : ℕ}


@[simp] theorem idc_coordCM_apply (e : Sym2 (Site d)) (ω : ConfigSpace (Sym2 (Site d))) :
    idc_coordCM e ω = if ω e then (1 : ℝ) else 0 := by rfl


end FK
end StatMech
