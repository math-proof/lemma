module
import all Def.StatisticalMechanics.Code.OSSS.AdaptiveCausalKernel.Part17
import all Def.StatisticalMechanics.Code.OSSS.AdaptiveCausalKernel.Part2
import all Def.StatisticalMechanics.Code.OSSS.AdaptiveCausalKernel.Part22
import all Def.StatisticalMechanics.Code.OSSS.AdaptiveCausalKernel.Part23
import all Def.StatisticalMechanics.Code.OSSS.AdaptiveCausalKernel.Part5
public import Theorem.StatisticalMechanics.Code.OSSS.AdaptiveCodingLaw.Part3
public import Theorem.StatisticalMechanics.Code.OSSS.AdaptiveTau
public import Theorem.StatisticalMechanics.Code.OSSS.AdaptDisintegration.Part4
public import Theorem.StatisticalMechanics.Code.OSSS.PredictableTreeQuery
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Def.StatisticalMechanics.Code.OSSS.AdaptiveCausalKernel.Part23
open scoped BigOperators
open MeasureTheory
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCausalKernel.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace OSSS

namespace AdaptiveCausalKernel

open Coding Monotonic

variable {E : Type*} [Fintype E] [DecidableEq E]


theorem tripleScheduleProduct_eq_static (μ : ConfigSpace E → ℝ)
    (F : Finset E) (base left right : ConfigSpace E)
    (schedule : List (E × TripleMode)) (hnd : (schedule.map Prod.fst).Nodup) :
    tripleScheduleProduct μ F base left right schedule =
      staticTripleScheduleProduct μ F base left right schedule := by
  induction schedule generalizing F with
  | nil => rfl
  | cons p tail ih =>
      have hp : p.1 ∉ tail.map Prod.fst := (List.nodup_cons.mp hnd).1
      have htail : (tail.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      rw [tripleScheduleProduct, staticTripleScheduleProduct, List.map_cons, List.prod_cons]
      simp only [List.idxOf_cons_self, List.take_zero, List.map_nil, List.toFinset_nil,
        Finset.union_empty]
      rw [ih (insert p.1 F) htail]
      unfold staticTripleScheduleProduct
      apply congrArg (fun z =>
        tripleWeight p.2 (condProbClosed μ F base p.1)
          (condProbClosed μ F left p.1) (condProbClosed μ F right p.1)
          (base p.1) (left p.1) (right p.1) * z)
      apply congrArg List.prod
      apply List.map_congr_left
      intro q hq
      have hpq : p ≠ q := by
        intro hpq
        subst q
        exact hp (List.mem_map_of_mem hq)
      rw [List.idxOf_cons_ne tail hpq]
      simp only [List.take_succ_cons, List.map_cons, List.toFinset_cons,
        Finset.union_insert, Finset.insert_union]

theorem tripleJointProb_eq_tripleScheduleProduct (μ : ConfigSpace E → ℝ)
    (F : Finset E) (base left right : ConfigSpace E) {R : Finset E}
    (S : TripleOrder R) :
    tripleJointProb μ F base left right S =
      tripleScheduleProduct μ F base left right (tripleRealizedSchedule S base) := by
  induction S generalizing F base with
  | done => rfl
  | @node R e he mode closed opened ihc iho =>
      rw [tripleJointProb, tripleRealizedSchedule, tripleScheduleProduct]
      by_cases hb : base e
      · simp only [hb, if_true]
        exact congrArg
          (fun z => tripleWeight mode (condProbClosed μ F base e)
            (condProbClosed μ F left e) (condProbClosed μ F right e)
            true (left e) (right e) * z)
          (iho (insert e F) base)
      · simp only [hb, Bool.false_eq_true, if_false]
        exact congrArg
          (fun z => tripleWeight mode (condProbClosed μ F base e)
            (condProbClosed μ F left e) (condProbClosed μ F right e)
            false (left e) (right e) * z)
          (ihc (insert e F) base)

theorem staticTripleScheduleProduct_eq_prod_realized
    (μ : ConfigSpace E → ℝ) (S : TripleOrder (Finset.univ : Finset E))
    (base left right : ConfigSpace E) :
    staticTripleScheduleProduct μ ∅ base left right (tripleRealizedSchedule S base) =
      ∏ i : Fin (Fintype.card E),
        tripleWeight (tripleModeAt S base (realizedEquiv S.leftOrder base i))
          (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) base i)
          (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) left i)
          (thr μ (realizedEquiv S.leftOrder base : Fin (Fintype.card E) → E) right i)
          (base (realizedEquiv S.leftOrder base i))
          (left (realizedEquiv S.leftOrder base i))
          (right (realizedEquiv S.leftOrder base i)) := by
  let schedule := tripleRealizedSchedule S base
  let sigma := realizedEquiv S.leftOrder base
  let g : E → ℝ := fun e =>
    tripleWeight (tripleModeAt S base e)
      (thr μ (sigma : Fin (Fintype.card E) → E) base (sigma.symm e))
      (thr μ (sigma : Fin (Fintype.card E) → E) left (sigma.symm e))
      (thr μ (sigma : Fin (Fintype.card E) → E) right (sigma.symm e))
      (base e) (left e) (right e)
  have hfac : (schedule.map fun p =>
      let before := ((schedule.take (schedule.idxOf p)).map Prod.fst).toFinset
      tripleWeight p.2 (condProbClosed μ before base p.1)
        (condProbClosed μ before left p.1) (condProbClosed μ before right p.1)
        (base p.1) (left p.1) (right p.1)).prod =
      (schedule.map fun p => g p.1).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    simp only
    rw [tripleRealizedSchedule_mode S base p hp]
    rw [← idxOf_fst_tripleRealizedSchedule S base p hp]
    rw [List.map_take]
    rw [show schedule.map Prod.fst = realizedList S.leftOrder base from
      tripleRealizedSchedule_map_fst S base]
    rw [← thr_realizedEquiv μ S.leftOrder base base p.1]
    rw [← thr_realizedEquiv μ S.leftOrder base left p.1]
    rw [← thr_realizedEquiv μ S.leftOrder base right p.1]
  unfold staticTripleScheduleProduct
  simp only [Finset.empty_union]
  rw [show tripleRealizedSchedule S base = schedule from rfl, hfac]
  rw [show (schedule.map fun p => g p.1) = (realizedList S.leftOrder base).map g from by
    change (tripleRealizedSchedule S base).map (g ∘ Prod.fst) =
      (realizedList S.leftOrder base).map g
    rw [← List.map_map, tripleRealizedSchedule_map_fst]]
  rw [← List.prod_toFinset g (realizedList_nodup S.leftOrder base)]
  rw [realizedList_toFinset]
  rw [← sigma.prod_comp g]
  apply Finset.prod_congr rfl
  intro i _
  simp [g, sigma]


end AdaptiveCausalKernel
end OSSS
end StatMech
