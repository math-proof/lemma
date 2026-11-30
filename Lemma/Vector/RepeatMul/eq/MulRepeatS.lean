import Lemma.Vector.GetMul.eq.MulGetS
import Lemma.Vector.GetRepeat.eq.Get_Mod.of.Lt_Mul
open Vector


@[path]
private lemma main
  [Mul α]
-- given
  (x y : List.Vector α n)
  (d : ℕ) :
-- imply
  (x * y).repeat d = x.repeat d * y.repeat d := by
-- proof
  ext i
  rw [GetMul.eq.MulGetS.fin]
  repeat rw [GetRepeat.eq.Get_Mod.of.Lt_Mul.fin]
  rw [GetMul.eq.MulGetS.fin]

/-- The function view of `MulRepeatS`: repeating a pointwise product is the product of the repeats. -/
@[path]
private lemma Fun
  [Mul α]
-- given
  (x y : Fin n → α)
  (d : ℕ) :
-- imply
  Function.repeat (Function.map₂ x (fun a b => a * b) y) d =
    Function.map₂ (Function.repeat x d) (fun a b => a * b) (Function.repeat y d) := by
-- proof
  funext i
  simp [Function.repeat, Function.map₂, Function.replicate, Function.flatten]


-- created on 2025-12-04
-- updated on 2026-11-30
