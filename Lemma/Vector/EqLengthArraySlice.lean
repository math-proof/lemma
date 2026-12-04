import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector
import Lemma.Nat.EqMin.of.Le
open Nat


@[path]
private lemma main
-- given
  (s : List.Vector α (m * n))
  (i : Fin m) :
-- imply
  (s.array_slice (i * n) n).length = n := by
-- proof
  have : (s.array_slice (i * n) n).length = n ⊓ (m * n - i * n) := by rfl
  rw [this]
  apply EqMin.of.Le
  rw [mul_comm]
  rw [mul_comm (b := n)]
  apply Le_SubMulS.left

@[path]
private lemma Fun
-- given
  (i : Fin m) :
-- imply
  n ⊓ (m * n - i * n) = n := by
-- proof
  apply EqMin.of.Le
  rw [mul_comm]
  rw [mul_comm (b := n)]
  apply Le_SubMulS.left


-- created on 2025-05-07
-- updated on 2026-12-04
