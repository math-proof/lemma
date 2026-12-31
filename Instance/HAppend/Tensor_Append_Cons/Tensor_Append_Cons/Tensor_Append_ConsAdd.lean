module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
@[expose] public section
open Bool Nat Int List Lean


/--
Append two tensors with batching.
-/
instance instTensorPart2_HAppend_Tensor_Append_Cons_Tensor_Append_Cons_Tensor_Append_ConsAdd : HAppend (Tensor α (b_z ++ m :: s)) (Tensor α (b_z ++ n :: s)) (Tensor α (b_z ++ (m + n) :: s)) where
  hAppend A B :=
    let a : List.Vector (List.Vector α (m * s.prod)) b_z.prod := cast (by simp) (A.data.splitAt b_z.length)
    let b : List.Vector (List.Vector α (n * s.prod)) b_z.prod := cast (by simp) (B.data.splitAt b_z.length)
    ⟨cast (congrArg (List.Vector α) (by grind)) (List.Vector.map₂ HAppend.hAppend a b).flatten⟩

/--
Append two NDArrays with batching.
-/
instance instTensorPart2_HAppend_NDArray_Append_Cons_NDArray_Append_Cons_NDArray_Append_ConsAdd : HAppend (NDArray α (b_z ++ m :: s)) (NDArray α (b_z ++ n :: s)) (NDArray α (b_z ++ (m + n) :: s)) where
  hAppend A B :=
    let a : Fin b_z.prod → Fin (m * s.prod) → α :=
      cast (by simp) (Function.splitAt A.data b_z.length)
    let b : Fin b_z.prod → Fin (n * s.prod) → α :=
      cast (by simp) (Function.splitAt B.data b_z.length)
    have h_rows : m * s.prod + n * s.prod = (m + n) * s.prod := by
      rw [Nat.add_mul]
    have h_out : b_z.prod * ((m + n) * s.prod) = (b_z ++ (m + n) :: s).prod := by
      simp [List.prod_append, List.prod_cons]
    ⟨cast (congrArg (fun k => Fin k → α) h_out)
      (Function.flatten fun i =>
        cast (congrArg (fun k => Fin k → α) h_rows) (Fin.append (a i) (b i)))⟩
