import Lemma.Finset.NeUnivEmpty.of.Gt_0
import Lemma.Vector.SEqSumS.of.All_SEq.Ne_Empty
import Instance.HEqual.FunctionFin.FunctionFin
open Finset Vector


@[path]
private lemma main
  [AddCommMonoid α]
  {x : Fin m → List.Vector α n}
  {y : Fin m → List.Vector α n'}
-- given
  (h_m : m > 0)
  (h : ∀ i : Fin m, x[i] ≃ y[i]) :
-- imply
  ∑ i : Fin m, x[i] ≃ ∑ i : Fin m, y[i] := by
-- proof
  apply SEqSumS.of.All_SEq.Ne_Empty
  ·
    apply NeUnivEmpty.of.Gt_0 h_m
  ·
    simpa using h

@[path]
private lemma Fun
  [AddCommMonoid α]
  {x : Fin m → Fin n → α}
  {y : Fin m → Fin n' → α}
-- given
  (h_m : m > 0)
  (h : ∀ i : Fin m, x[i] ＝ y[i]) :
-- imply
  ∑ i : Fin m, x[i] ＝ ∑ i : Fin m, y[i] := by
-- proof
  apply SEqSumS.of.All_SEq.Ne_Empty.fun
  ·
    apply NeUnivEmpty.of.Gt_0 h_m
  ·
    simpa using h


-- created on 2025-11-05
-- updated on 2026-12-07
