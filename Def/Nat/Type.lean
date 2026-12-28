module
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
@[expose] public section


def Nat.Bset (n : ℕ) := {p : Nat.Partition n //
  p.parts.Nodup ∧ ∀ e ∈ p.parts, e % 2 = 0 → 2 * (p.parts.filter (fun i => i % 2 = 1)).card < e}
