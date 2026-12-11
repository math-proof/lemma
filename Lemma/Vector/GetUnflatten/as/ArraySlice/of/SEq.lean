import Lemma.Bool.SEq.of.SEq.SEq
import Lemma.Vector.GetUnflatten.as.ArraySlice
import Lemma.Vector.SEqArraySliceS.of.SEq.Eq.Eq
import Instance.HEqual.FunctionFin.FunctionFin
open Vector Bool


@[path]
private lemma main
  {v : List.Vector α N}
  {v' : List.Vector α (m * n)}
-- given
  (h : v' ≃ v)
  (i : Fin m) :
-- imply
  v'.unflatten[i] ≃ v.array_slice (i * n) n := by
-- proof
  apply SEq.of.SEq.SEq (c := v'.array_slice (i * n) n)
  ·
    apply GetUnflatten.as.ArraySlice
  ·
    apply SEqArraySliceS.of.SEq.Eq.Eq rfl rfl h.symm

@[path]
private lemma Fun
  {v : Fin N → α}
  {v' : Fin (m * n) → α}
-- given
  (h : v' ＝ v)
  (i : Fin m) :
-- imply
  v'.unflatten[i] ＝ v.array_slice (i * n) n := by
-- proof
  apply SEq.of.SEq.SEq (Vector := fun k => Fin k → α)
    (c := v'.array_slice (i * n) n)
  ·
    apply GetUnflatten.as.ArraySlice.fun
  ·
    apply SEqArraySliceS.of.SEq.Eq.Eq.fun rfl rfl
    exact SEq.symm h


-- created on 2025-05-31
-- updated on 2026-12-07
