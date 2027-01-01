module
public import Abbrev.Perm.Type.Nat
@[expose] public section


namespace Equiv.Perm

/-- Recursive descending word: [s_{i+k-1}, s_{i+k-2}, ..., s_i] -/
def descendingWordRec {n : ℕ} : (i k : ℕ) → (h : i + k ≤ n - 1) → Word n
  | _, 0, _ => []
  | i, k + 1, h => ⟨i + k, by omega⟩ :: descendingWordRec i k (by omega)

end Equiv.Perm
