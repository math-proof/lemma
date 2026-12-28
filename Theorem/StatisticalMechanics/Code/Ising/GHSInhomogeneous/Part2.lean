module
import all Def.StatisticalMechanics.Code.Ising.GHSInhomogeneous
import all Def.StatisticalMechanics.Code.Sharpness.Simon.Part3
public import Theorem.StatisticalMechanics.Code.Ising.GHSLebowitz.Part11
public import Theorem.StatisticalMechanics.Code.Ising.GHSInhomVertexPartition.Part3
public import Theorem.StatisticalMechanics.Code.Ising.FiniteVolumeRelabel
public import Theorem.StatisticalMechanics.Code.Ising.FiniteVolumeSum
public import Theorem.StatisticalMechanics.Code.Sharpness.GHSConcavity
public import Def.StatisticalMechanics.Code.Ising.GHSInhomogeneous
open scoped BigOperators symmDiff
open Finset SimpleGraph Set
set_option maxHeartbeats 2400000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Ising/GHSInhomogeneous.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Ising

open StatMech.Sharpness

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]


theorem ghsiExp2_factor (K : Sym2 V → ℝ) (hf : V → ℝ)
    (f g : ConfigSpace V → ℝ) :
    ghsiExp2 G K hf (fun a b => f a * g b) =
      expJ G.edgeFinset K hf f * expJ G.edgeFinset K hf g := by
  unfold ghsiExp2 expJ
  have hZ : ZJ G.edgeFinset K hf ≠ 0 := (ZJ_pos _ _ _).ne'
  field_simp [hZ]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring


end StatMech.Ising
