import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat
import Def.Tensor.Nat


@[path]
private lemma main
  [Add α] [Zero α]
  {d : ℕ}
-- given
  (h_s : d < s.length)
  (h : d > 0)
  (X : Tensor α s) :
-- imply
  (X.sum d).length = X.length := by
-- proof
  cases s with
  | nil =>
    simp at h_s
  | cons m s =>
    cases d with
    | zero =>
      exact (Nat.not_lt_zero 0 h).elim
    | succ d =>
      rfl

@[path]
private lemma ndarray
  [Add α] [Zero α]
  {d : ℕ}
-- given
  (h_s : d < s.length)
  (h : d > 0)
  (X : NDArray α s) :
-- imply
  (X.sum d).length = X.length := by
-- proof
  cases s with
  | nil =>
    simp at h_s
  | cons m s =>
    cases d with
    | zero =>
      exact (Nat.not_lt_zero 0 h).elim
    | succ d =>
      rfl


-- created on 2025-06-24
-- updated on 2026-12-10
