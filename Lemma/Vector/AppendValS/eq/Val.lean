import Def.FunctionFin.FunctionFin.Eq
import Mathlib.Data.Fin.Tuple.Basic
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Vector
import Lemma.List.EqAppendTake__Drop
import Lemma.Vector.ValCast.eq.Val.of.Eq
open List
open Vector


@[path]
private lemma main
-- given
  (v : List.Vector α (m + n)) :
-- imply
  (v.take m).val ++ (v.drop m).val = v.val := by
-- proof
  simp [List.Vector.take]
  simp [List.Vector.drop]
  cases v
  simp

@[path]
private lemma Fun
-- given
  (v : Fin (m + n) → α) :
-- imply
  (v.take m).cast (by omega) ++ (v.drop m).cast (by omega) = v := by
-- proof
  have ht : min m (m + n) = m := by rw [Nat.min_eq_left]; omega
  have hd : (m + n) - m = n := by omega
  have h2 : List.ofFn ((v.take m).cast (by omega)) = List.ofFn (v.take m) := by
    exact ValCast.eq.Val.of.Eq.fun (α := α) (n := min m (m + n)) (m := m) (by omega) (v.take m)
  have h3 : List.ofFn ((v.drop m).cast (by omega)) = List.ofFn (v.drop m) := by
    exact ValCast.eq.Val.of.Eq.fun (α := α) (n := (m + n) - m) (m := n) (by omega) (v.drop m)
  have h4 : List.ofFn (v.take m) = List.take m (List.ofFn v) := by
    rw [← List.Vector.toList_ofFn, Function.take, List.Vector.ofFn_get,
      List.Vector.toList_take, List.Vector.toList_ofFn]
  have h5 : List.ofFn (v.drop m) = List.drop m (List.ofFn v) := by
    rw [← List.Vector.toList_ofFn, Function.drop, List.Vector.ofFn_get,
      List.Vector.toList_drop, List.Vector.toList_ofFn]
  have h_main : List.ofFn ((v.take m).cast (by omega) ++ (v.drop m).cast (by omega)) =
      List.ofFn v := by
    have h_app : ((v.take m).cast (by omega) ++ (v.drop m).cast (by omega)) =
        Fin.append ((v.take m).cast (by omega)) ((v.drop m).cast (by omega)) := rfl
    rw [h_app, List.ofFn_fin_append, h2, h3, h4, h5, List.take_append_drop]
  exact List.ofFn_injective h_main


-- created on 2025-05-09
-- updated on 2026-12-02
