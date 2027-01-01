module
public import Structure.Data.Tensor.Defs
@[expose] public section


/-- [Stack](https://docs.pytorch.org/docs/stable/generated/torch.vstack.html) tensors along the first axis. -/
def Tensor.vstack (A : Tensor α (n :: s)) (B : Tensor α (m :: s)) :
  Tensor α ((n + m) :: s) :=
  ⟨cast (by simp [Nat.right_distrib]) (A.data ++ B.data)⟩

/-- [Stack](https://docs.pytorch.org/docs/stable/generated/torch.vstack.html) flat arrays in row-major order. -/
def NDArray.vstack (A : NDArray α (n :: s)) (B : NDArray α (m :: s)) :
  NDArray α ((n + m) :: s) :=
  ⟨cast (by simp [Nat.right_distrib]) (Fin.append A.data B.data)⟩

/-- [Stack](https://docs.pytorch.org/docs/stable/generated/torch.vstack.html) Torch tensors along the first axis. -/
def Torch.Tensor.vstack {α : Type _} {n m : ℕ} {s : List ℕ}
  (A : Torch.Tensor α (n :: s)) (B : Torch.Tensor α (m :: s)) :
  Torch.Tensor α ((n + m) :: s) :=
  ⟨fun (i, j) => Fin.append (fun a => A.data (a, j)) (fun b => B.data (b, j)) i⟩
