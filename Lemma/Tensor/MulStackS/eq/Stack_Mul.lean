import Lean
import Instance.Data.Tensor.Tensor
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.Stack.Unexpander
import Def.Tensor.Unexpander
import Lemma.Vector.FlattenMul.eq.MulFlattenS
import Lemma.Vector.MulMapS.eq.Map_FunMul
import Lemma.Vector.MapMap.eq.Map_Comp
import Def.FunctionFin_Tensor.Tensor_Cons
open Vector Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.MulStackS.eq.Stack_Mul)
- [comm](?lemma=Tensor.Stack_Mul.eq.MulStackS)
-/
@[path, comm]
private lemma main
  [Mul α]
-- given
  (A B : Tensor α (s₀ :: s)) :
-- imply
  ([i < s₀] A[i]) * [i < s₀] B[i] = [i < s₀] A[i] * B[i] := by
-- proof
  unfold Stack Tensor.OfVector
  simp only [HMul.hMul]
  simp only [Mul.mul]
  apply Eq.of.EqDataS
  simp [GetElem.getElem]
  let a := (List.Vector.range s₀).map fun x => (A.get x).data
  let b := (List.Vector.range s₀).map fun x => (B.get x).data
  repeat erw [MapMap.eq.Map_Comp]
  show a.flatten * b.flatten = ((List.Vector.range s₀).map fun x => (A.get x).data * (B.get x).data).flatten
  rw [MulFlattenS.eq.FlattenMul]
  congr
  apply MulMapS.eq.Map_FunMul

@[path, comm]
private lemma ndarray
  [Mul α]
-- given
  (A B : NDArray α (s₀ :: s)) :
-- imply
  NDArray.Stack s₀ (fun i => A[i]) * [i : s₀] B[i] = [i : s₀] A[i] * B[i] := by
-- proof
  rfl


-- created on 2025-07-03
-- updated on 2026-12-11
