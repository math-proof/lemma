module
import all Def.StatisticalMechanics.Code.FK.EdwardsSokal.Part5
import all Def.StatisticalMechanics.Code.IsingFK.EsWired.Part2
import all Def.StatisticalMechanics.Code.IsingFK.EsWired.Part5
public import Mathlib
public import Theorem.StatisticalMechanics.Code.FK.EdwardsSokal.Part7
public import Theorem.StatisticalMechanics.Code.FK.MonoBC.Part4
public import Theorem.StatisticalMechanics.Code.IsingFK.Coloring.Part6
public import Theorem.StatisticalMechanics.Code.Lattice.BoundaryConditions.Part10
public import Def.StatisticalMechanics.Code.IsingFK.EsWired.Part5
open scoped BigOperators


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/IsingFK/EsWired.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace IsingFK

open StatMech.FK StatMech.Potts StatMech.Lattice

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]


variable (bdry : V → Prop) [DecidablePred bdry]


theorem esZWired_eq_pottsZWired {q : ℕ} [NeZero q] (b : Fin q) (β J : ℝ) :
    esZWired G bdry q b (1 - Real.exp (-(β * J)))
      = esFirstConst G β J * pottsZWired G bdry q b β J := by
  unfold esZWired pottsZWired
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => esWeightWired_sum_omega G bdry b β J σ


end IsingFK
end StatMech
