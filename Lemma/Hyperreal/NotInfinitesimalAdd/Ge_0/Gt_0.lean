import Lemma.Hyperreal.NotInfinitesimalAdd.Gt_0.Ge_0
import Lemma.Nat.Add
open Hyperreal Nat


@[path]
private lemma main
  {r : ℝ}
  {x : ℝ*}
-- given
  (h_r : r > 0)
  (h : x ≥ 0) :
-- imply
  ¬(r + x) → 0 := by
-- proof
  rw [Add.comm]
  apply NotInfinitesimalAdd.Gt_0.Ge_0
  repeat assumption


-- created on 2025-12-21
-- updated on 2027-01-01
