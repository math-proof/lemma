module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Foundations.ProductMeasure.Part2
public import Theorem.StatisticalMechanics.Code.Lattice.PlanarDual.Part10
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/STT.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Universality

@[expose]
def kappaSquare (p0 p1 : ℝ) : ℝ := p0 + p1 - 1


@[expose]
def kappaTri (p0 p1 p2 : ℝ) : ℝ := p0 + p1 + p2 - p0 * p1 * p2 - 1


def kappaHex (p0 p1 p2 : ℝ) : ℝ := -kappaTri (1 - p0) (1 - p1) (1 - p2)


@[expose]
def IsCriticalSquare (p0 p1 : ℝ) : Prop := kappaSquare p0 p1 = 0


@[expose]
def IsCriticalTri (p0 p1 p2 : ℝ) : Prop := kappaTri p0 p1 p2 = 0


@[expose]
def IsCriticalHex (p0 p1 p2 : ℝ) : Prop := kappaHex p0 p1 p2 = 0


end Universality
end StatMech
