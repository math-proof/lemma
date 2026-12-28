module
import all Def.StatisticalMechanics.Code.Sharpness.Simon.Part2
import all Def.StatisticalMechanics.Code.Sharpness.Simon.Part3
import all Def.StatisticalMechanics.Code.Sharpness.Simon
import all Def.StatisticalMechanics.Code.FrontierA.GrahamCorrections
import all Def.StatisticalMechanics.Code.FrontierA.GrahamGraphAdapter
import all Def.StatisticalMechanics.Code.Ising.GKS.Part4
import all Def.StatisticalMechanics.Code.Sharpness.CurrentRep.Part3
import all Def.StatisticalMechanics.Code.Sharpness.CurrentRep.Part4
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCorrections.Part3
public import Theorem.StatisticalMechanics.Code.Sharpness.CurrentRep.Part5
public import Instance.StatisticalMechanics.Code.FrontierA.GrahamGraphAdapter
open Finset SimpleGraph
open scoped BigOperators
open Classical


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/GrahamGraphAdapter.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA

open StatMech.Ising StatMech.Sharpness

variable {V : Type*} [Fintype V] [DecidableEq V]


theorem grahamGraph_edgeFinset
    (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) :
    (grahamGraph E).edgeFinset = E := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
      rw [SimpleGraph.mem_edgeFinset]
      constructor
      · intro h
        exact h.1
      · intro hE
        exact ⟨hE, by
          intro hxy
          have hEq : x = y := Sym2.mk_isDiag_iff.mp hxy
          subst y
          exact hdiag s(x, x) hE (Sym2.mk_isDiag_iff.mpr rfl)⟩


theorem grahamGraph_boltzmannJ_eq_wJ
    (E : Finset (Sym2 V)) (J : Sym2 V -> Real)
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (s : ConfigSpace V) :
    boltzmannJ (grahamGraph E) 1 J s = wJ E J (fun _ => 0) s := by
  unfold boltzmannJ wJ
  rw [grahamGraph_edgeFinset E hdiag]
  simp


theorem grahamGraph_expectationJ_eq_expJ
    (E : Finset (Sym2 V)) (J : Sym2 V -> Real)
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (A : Finset V) :
    expectationJ (grahamGraph E) 1 J A =
      expJ E J (fun _ => 0) (spinProd A) := by
  unfold expectationJ expJ partitionJ ZJ
  simp_rw [grahamGraph_boltzmannJ_eq_wJ E J hdiag]


theorem grahamGraph_expectationJ_pair
    (E : Finset (Sym2 V)) (J : Sym2 V -> Real)
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag) (x y : V) :
    expectationJ (grahamGraph E) 1 J (grahamPairSupport x y) =
      grahamTwoPoint E J x y := by
  rw [grahamGraph_expectationJ_eq_expJ E J hdiag]
  rfl

end StatMech.FrontierA
