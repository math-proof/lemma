module
public import Syntax.Term.Get_SliceSlice
public import Instance.Coe.Function_Matrix_Fin.Tensor
public import Def.Tensor.Tensor_InsertIdx.Nat
public meta section


namespace Matrix.BatchSlice

/-- For a batch of streams, `V[:, _, :n]` takes the first `n` rows and
inserts a singleton axis after the batch axis, giving shape `[g, 1, n, p]`. -/
scoped syntax:max (name := batchPrefixUnsqueeze) (priority := high + 1)
  term noWs "[:" ", " "_" ", " ":" withoutPosition(term:60) "]" : term

macro_rules
  | `($x[:, _, :$stop]) =>
    `((fun {g n p : Nat} {α : Type _} (A : Fin g → Matrix (Fin n) (Fin p) α) =>
      @id (Torch.Tensor α [g, 1, n, p]) ((A : Torch.Tensor α [g, n, p]).unsqueeze 1)) $x[:, :$stop])

end Matrix.BatchSlice
