import Lemma.Fin.Any_Eq_AddMul.of.Lt_Mul
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Vector.GetExp.eq.ExpGet
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
open Nat Vector Fin Exp


@[path]
private lemma main
  [Exp α]
-- given
  (x : List.Vector (List.Vector α n) m) :
-- imply
  exp x.flatten = (exp x).flatten := by
-- proof
  ext t
  have h_t := t.isLt
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.of.Lt_Mul h_t
  rw [GetExp.eq.ExpGet.fin]
  repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
  repeat rw [GetExp.eq.ExpGet.fin]

/-- The function view of `ExpFlatten`: exponentiating a flattened matrix is flattening its
entrywise exponential. -/
@[path]
private lemma Fun
  [Exp α]
-- given
  (x : Fin m → Fin n → α) :
-- imply
  Exp.exp x.flatten = Function.flatten (Function.map x Exp.exp) := by
-- proof
  funext i
  rfl


-- created on 2025-11-29
-- updated on 2026-11-30
