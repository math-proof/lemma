module
import all Abbrev.StatisticalMechanics.Code.FrontierB.FiniteCurrentLaw
import all Def.StatisticalMechanics.Code.FrontierB.FiniteBoundaryCurrentLaw
import all Def.StatisticalMechanics.Code.FrontierB.FiniteBoundaryCurrentLaw.Part2
public import Theorem.StatisticalMechanics.Code.FrontierB.FiniteCurrentTightness
public import Def.StatisticalMechanics.Code.FrontierB.FiniteBoundaryCurrentLaw.Part2
open MeasureTheory
open scoped ENNReal BigOperators


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierB/FiniteBoundaryCurrentLaw.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierB

open Sharpness

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]


theorem boundaryCurrentPMF_apply (beta : ℝ) (J : Sym2 V → ℝ)
    (hbeta : 0 ≤ beta) (hJ : ∀ e, 0 ≤ J e) (interior : Finset V)
    (m : EdgeCurrent G) :
    boundaryCurrentPMF G beta J hbeta hJ interior m =
      boundaryCurrentRawMass G beta J interior m *
        (ENNReal.ofReal (boundaryCurrentSum G beta J interior))⁻¹ := by
  rw [boundaryCurrentPMF, PMF.normalize_apply,
    tsum_boundaryCurrentRawMass G beta J hbeta hJ interior]


end StatMech.FrontierB
