import Instance.Data.Vector.Basic.Arithmetic
import Theorem.Data.Vector.Basic


@[path]
private lemma main
  [Inv α]
-- given
  (a : α) :
-- imply
  (List.Vector.replicate n a)⁻¹ = List.Vector.replicate n a⁻¹ := by
-- proof
  simp [Inv.inv]
  ext i
  simp

@[path, Fun]
private lemma Fun
  [Inv α]
-- given
  (a : α) :
-- imply
  (Function.replicate n a)⁻¹ = Function.replicate n a⁻¹ := by
-- proof
  ext i
  simp [Function.replicate]


-- created on 2025-09-24
-- updated on 2026-11-29
