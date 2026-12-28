module
public import Mathlib.Data.Set.Card
@[expose] public section


def Nat.compSet' (m : ℕ) : Set (List ℕ) :=
    {d | (∀ p ∈ d, 0 < p) ∧ (∀ p ∈ d.tail, p ≠ 2) ∧ d.sum = m}

def Nat.head2Set (k : ℕ) : Set (List ℕ) := {d | d ∈ Nat.compSet' (k + 1) ∧ d.headI = 2}
