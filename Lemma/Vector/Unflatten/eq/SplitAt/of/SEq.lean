import Lemma.Bool.EqCast.of.SEq
import Lemma.Vector.SplitAt.eq.UnflattenCast
import Instance.HEqual.FunctionFin.FunctionFin
open Bool Vector


@[path]
private lemma main
  {s : List ℕ}
  {d : Fin s.length}
  {v : List.Vector α s.prod}
  {v' : List.Vector α ((s.take d).prod * (s.drop d).prod)}
-- given
  (h : v' ≃ v) :
-- imply
  v'.unflatten = v.splitAt d := by
-- proof
  unfold List.Vector.splitAt
  simp
  congr
  apply Eq_Cast.of.SEq h

@[path]
private lemma Fun
  {s : List ℕ}
  {d : Fin s.length}
  {v : Fin s.prod → α}
  {v' : Fin ((s.take d).prod * (s.drop d).prod) → α}
-- given
  (h : v' ＝ v) :
-- imply
  v'.unflatten = v.splitAt d := by
-- proof
  rw [SplitAt.eq.UnflattenCast.fun v d]
  congr 1
  exact Eq_Cast.of.SEq (Vector := fun k => Fin k → α) h


-- created on 2025-07-08
-- updated on 2026-12-10
