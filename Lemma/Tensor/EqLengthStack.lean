import Syntax.Data.Tensor.Stack
import Lemma.Vector.MapMap.eq.Map_Comp
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
open Vector


@[path]
private lemma fin
-- given
  (f : Fin n → Tensor α s) :
-- imply
  ([i < n] f[i]).length = n := by
-- proof
  unfold Stack Tensor.OfVector
  rw [MapMap.eq.Map_Comp]
  unfold Function.comp
  aesop

@[path]
private lemma ndarray_fin
-- given
  (f : Fin n → NDArray α s) :
-- imply
  ([i : n] f[i]).length = n :=
-- proof
  rfl

@[path]
private lemma main
-- given
  (f : ℕ → Tensor α s)
  (n : ℕ) :
-- imply
  ([i < n] f i).length = n :=
-- proof
  fin (fun i => f i)

@[path]
private lemma ndarray
-- given
  (f : ℕ → NDArray α s)
  (n : ℕ) :
-- imply
  ([i : n] f i).length = n :=
-- proof
  ndarray_fin (fun i => f i)


-- created on 2025-05-23
-- updated on 2026-11-30
