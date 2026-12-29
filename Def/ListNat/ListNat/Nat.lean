module
public import Mathlib.Data.Nat.Notation
@[expose] public section


/-- Left-pad with `1`s to length `n` (PyTorch-style rank alignment). -/
def List.pad1 (s : List ℕ) (n : ℕ) : List ℕ :=
  List.replicate (n - s.length) 1 ++ s

namespace Tensor
export List (pad1)
end Tensor
