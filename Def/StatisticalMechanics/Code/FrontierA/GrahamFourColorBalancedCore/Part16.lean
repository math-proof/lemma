module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Ising.GKS.Part5
public import Theorem.StatisticalMechanics.Code.Ising.GKS2.Part4
public import Theorem.StatisticalMechanics.Code.Ising.AizenmanBarsky.Part5
public import Theorem.StatisticalMechanics.Code.Ising.GHSThreePoint
public import Theorem.StatisticalMechanics.Code.Ising.CorrelationRatio
public import Theorem.StatisticalMechanics.Code.Ising.CurrentWeight.Part2
public import Theorem.StatisticalMechanics.Code.Sharpness.GhostCurrentRep
public import Theorem.StatisticalMechanics.Code.Sharpness.ClaimIsingFull.Part4
public import Theorem.StatisticalMechanics.Code.Sharpness.BackbonePropsFull.Part4
public import Theorem.StatisticalMechanics.Code.Sharpness.Simon.Part3
public import Theorem.StatisticalMechanics.Code.Walls.gc10ghostfourpoint
public import Theorem.StatisticalMechanics.Code.Walls.ghc_urselleqgap
public import Theorem.StatisticalMechanics.Code.Walls.vbgtriangle.Part3
public import Theorem.StatisticalMechanics.Code.Walls.gc7ghosteven
public import Instance.StatisticalMechanics.Code.FrontierA.GrahamFourColorBalancedCore.Part2
open scoped BigOperators symmDiff
open Finset


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/GrahamFourColorBalancedCore.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace GrahamGHS

open Ising

open Sharpness


namespace FourColor

variable {W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]


def FiberMinorCandidate (ends : ι → Sym2 W) (m : Finset ι) (A B : Finset W)
    (u v : W) : Prop :=
  Fintype.card (leftFiber ends m A B u v) ≤ Fintype.card (rightFiber ends m A B u v)


def GrahamFiberMinor (ends : ι → Sym2 W) (m : Finset ι) (j k l zero : W) : Prop :=
  Fintype.card (leftFiber ends m {j, k} {k, l} k zero)
    ≤ Fintype.card (rightFiber ends m {j, k} {k, l} k zero)


@[expose]
noncomputable def rowSupportWeight (ends : ι → Sym2 W) (m K : Finset ι) : ℕ :=
  Fintype.card (boundarySector ends K ∅) *
    Fintype.card (boundarySector ends (m \ K) ∅)

@[expose]
def LeftRowSupport (ends : ι → Sym2 W) (m : Finset ι) (j k l zero : W)
    (K : Finset ι) : Prop :=
  Sharpness.RandomCurrent.sources ends K = {j, k} ∧
    Sharpness.RandomCurrent.sources ends (m \ K) = {k, l} ∧
    ¬ Sharpness.RandomCurrent.connK ends K k zero ∧
    ¬ Sharpness.RandomCurrent.connK ends (m \ K) k zero

@[expose]
def RightRowSupport (ends : ι → Sym2 W) (m : Finset ι) (j k l zero : W)
    (K : Finset ι) : Prop :=
  Sharpness.RandomCurrent.sources ends K = {j, k} ∆ {k, l} ∧
    (∃ P : Finset ι, P ⊆ K ∧ Sharpness.RandomCurrent.sources ends P = {j, k}) ∧
    Sharpness.RandomCurrent.sources ends (m \ K) = ∅ ∧
    ¬ Sharpness.RandomCurrent.connK ends K k zero ∧
    ¬ Sharpness.RandomCurrent.connK ends (m \ K) k zero

@[expose]
noncomputable def leftRowSupports (ends : ι → Sym2 W) (m : Finset ι)
    (j k l zero : W) : Finset (Finset ι) := by
  classical
  exact m.powerset.filter (LeftRowSupport ends m j k l zero)

@[expose]
noncomputable def rightRowSupports (ends : ι → Sym2 W) (m : Finset ι)
    (j k l zero : W) : Finset (Finset ι) := by
  classical
  exact m.powerset.filter (RightRowSupport ends m j k l zero)


@[expose]
noncomputable def GrahamWeightedRowMinor (ends : ι → Sym2 W) (m : Finset ι)
    (j k l zero : W) : Prop := by
  classical
  exact
    (∑ K ∈ leftRowSupports ends m j k l zero, rowSupportWeight ends m K)
      ≤ ∑ K ∈ rightRowSupports ends m j k l zero, rowSupportWeight ends m K

@[expose]
def leftRowSupportIndex (ends : ι → Sym2 W) (m : Finset ι) (j k l zero : W) :=
  {K : Finset ι // K ⊆ m ∧ LeftRowSupport ends m j k l zero K}

@[expose]
def leftRowData (ends : ι → Sym2 W) (m : Finset ι) (j k l zero : W) :=
  Σ K : leftRowSupportIndex ends m j k l zero,
    boundarySector ends K.1 {j, k} × boundarySector ends (m \ K.1) {k, l}

end FourColor
end GrahamGHS
end StatMech
