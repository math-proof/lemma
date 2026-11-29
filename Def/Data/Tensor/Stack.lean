module

public import Def.Data.Tensor.Defs.Part3

@[expose] public section

/--
[stack](https://docs.pytorch.org/docs/stable/generated/torch.stack.html)
-/
def Stack (n : ℕ) (f : Fin n → Tensor α shape) : Tensor α (n :: shape) :=
  Tensor.OfVector ((List.Vector.range n).map f)

def NDArray.Stack (n : ℕ) (f : Fin n → NDArray α shape) : NDArray α (n :: shape) :=
  ⟨fun j =>
    have h : j.val < n * shape.prod := j.isLt
    (f ⟨j.val / shape.prod, Nat.div_lt_of_lt_mul (n := shape.prod) (k := n) (by
      rw [Nat.mul_comm]
      exact h)⟩).data
      ⟨j.val % shape.prod, Nat.mod_lt _ (by
        rcases Nat.eq_zero_or_pos shape.prod with h' | h'
        · rw [h', Nat.mul_zero] at h
          exact absurd h (Nat.not_lt_zero _)
        · exact h')⟩⟩
