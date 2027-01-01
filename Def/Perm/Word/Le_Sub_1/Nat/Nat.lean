module
public import Abbrev.Perm.Type.Nat
@[expose] public section


namespace Equiv.Perm

/-- The finRange-based definition of descending word -/
def descendingWordFinRange {n : ℕ} (i k : ℕ) (h : i + k ≤ n - 1) : Word n :=
  (List.finRange k).map fun j => ⟨i + k - 1 - j.val, by omega⟩

end Equiv.Perm
