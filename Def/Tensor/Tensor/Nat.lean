module
public import Structure.Torch.Tensor.FunctionSize
public import Def.Function.Function
@[expose] public section


/-- Normalize exponentials along the selected axis, defaulting to the last.
A scalar or an axis past the shape is treated as a singleton. -/
noncomputable def Torch.Tensor.softmax {α : Type _} {s : List Nat} [Exp α]
    (X : Torch.Tensor α s) (d : Nat := s.length - 1) : Torch.Tensor α s :=
  match s, d with
  | [], _ => ⟨fun i => Function.softmax (fun _ : Fin 1 => X.data i) 0⟩
  | n :: _, 0 => ⟨fun i => Function.softmax (fun j : Fin n => X.data (j, i.2)) i.1⟩
  | _ :: t, d + 1 => ⟨fun i =>
      (Torch.Tensor.softmax (s := t) ⟨fun j => X.data (i.1, j)⟩ d).data i.2⟩
