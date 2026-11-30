import Lemma.Fin.Any_Eq_AddMul.of.Lt_Mul
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
open Nat Vector Fin


@[path]
private lemma main
-- given
  (m n : ℕ)
  (x : α) :
-- imply
  (List.Vector.replicate m (List.Vector.replicate n x)).flatten = List.Vector.replicate (m * n) x := by
-- proof
  ext t
  have h_t := t.isLt
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.of.Lt_Mul h_t
  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
  simp

/-- The function view of `FlattenReplicateReplicate`: flattening repeated rows of `x` is the
repeat of `x`. -/
@[path]
private lemma Fun
-- given
  (m n : ℕ)
  (x : α) :
-- imply
  Function.flatten (Function.replicate m (Function.replicate n x)) = Function.replicate (m * n) x := by
-- proof
  funext i
  simp [Function.flatten, Function.replicate]


-- created on 2025-11-30
-- updated on 2026-11-30
