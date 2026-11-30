import Lemma.Vector.GetMul.eq.MulGet
import Lemma.Vector.GetRepeat.eq.Get_Mod.of.Lt_Mul
open Vector


@[path]
private lemma main
  [Mul α]
-- given
  (x : List.Vector α n)
  (a : α)
  (d : ℕ) :
-- imply
  (x * a).repeat d = x.repeat d * a := by
-- proof
  ext i
  rw [GetMul.eq.MulGet.fin]
  repeat rw [GetRepeat.eq.Get_Mod.of.Lt_Mul.fin]
  rw [GetMul.eq.MulGet.fin]

/-- The function view of `MulRepeat`: repeating a scalar multiple is the scalar multiple of the repeat. -/
@[path]
private lemma Fun
  [Mul α]
-- given
  (x : Fin n → α)
  (a : α)
  (d : ℕ) :
-- imply
  Function.repeat (Function.map₂ x (fun a b => a * b) (Function.replicate n a)) d =
    Function.map₂ (Function.repeat x d) (fun a b => a * b) (Function.replicate (d * n) a) := by
-- proof
  funext i
  simp [Function.repeat, Function.map₂, Function.replicate, Function.flatten]


-- created on 2025-12-01
-- updated on 2026-11-30
