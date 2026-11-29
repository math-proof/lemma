import Instance.Data.Tensor.Tensor
import Syntax.Data.Tensor.Stack
import Lemma.Vector.AddFlattenS.eq.FlattenAdd
import Lemma.Vector.AddMapS.eq.Map_FunAdd
import Lemma.Vector.MapMap.eq.Map_Comp
open Vector Nat Tensor


@[path]
private lemma main
  [Add α]
-- given
  (A B : Tensor α (s₀ :: s)) :
-- imply
  ([i < s₀] A[i]) + [i < s₀] B[i] = [i < s₀] (A[i] + B[i]) := by
-- proof
  unfold Stack Tensor.OfVector
  simp only [HAdd.hAdd]
  simp only [Add.add]
  apply Eq.of.EqDataS
  simp [GetElem.getElem]
  let a := (List.Vector.range s₀).map fun x => (A.get x).data
  let b := (List.Vector.range s₀).map fun x => (B.get x).data
  repeat erw [MapMap.eq.Map_Comp]
  show a.flatten + b.flatten = ((List.Vector.range s₀).map fun x => (A.get x).data + (B.get x).data).flatten
  rw [AddFlattenS.eq.FlattenAdd]
  congr
  apply AddMapS.eq.Map_FunAdd

@[path]
private lemma ndarray
  [Add α]
-- given
  (A B : NDArray α (s₀ :: s)) :
-- imply
  [i : s₀] A[i] + [i : s₀] B[i] = [i : s₀] (A[i] + B[i]) :=
-- proof
  rfl


-- created on 2025-07-20
-- updated on 2026-11-29
