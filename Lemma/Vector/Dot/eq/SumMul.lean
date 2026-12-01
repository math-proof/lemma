import Def.Function.Type
import Instance.Data.Vector.Basic.Dot
import Lemma.Nat.EqMax
import Lemma.Vector.EqResize
open Nat Vector


/--
attribute generated:
- [path](?lemma=Vector.Dot.eq.SumMul)
- [comm](?lemma=Vector.Dot.eq.SumMul)
-/
@[path, comm]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (a b : List.Vector α n) :
-- imply
  a ⬝ᵥ b = (a * b).sum := by
-- proof
  dsimp only [Dot.dot]
  rw [EqMax]
  rw [EqResize a, EqResize b]

/-- The function view of `SumMul`: the dot product as a sum of pointwise products. -/
@[path, comm]
private lemma Fun
  [AddCommMonoid α] [Mul α]
-- given
  (x y : Fin n → α) :
-- imply
  x ⬝ᵥ y = (x * y).sum := by
-- proof
  rw [Function.sum, finsum_eq_sum_of_fintype]
  rfl


-- created on 2026-07-15
-- updated on 2026-11-30
