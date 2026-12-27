module

public import Initialize.Tactic.Attr.Basic
public import Class.Algebra.ODot
public import Notation.Infixl.Odot

@[expose] public section


-- Define the all-prefix-sums function
def all_prefix_sums [Inhabited α] [OPlus α] (s : List α) (t : α := default) : List α :=
  match s, t with
  | [], _  => []
  | s₀ :: s, sum => (sum ⊕ s₀) :: all_prefix_sums s (sum ⊕ s₀)


