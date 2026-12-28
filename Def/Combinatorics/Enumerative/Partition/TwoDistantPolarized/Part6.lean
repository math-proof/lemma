module
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.List.Indexes
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Theorem.Combinatorics.Enumerative.Partition.TwoDistantPolarized.Part5


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/TwoDistantPolarized.lean -/
namespace MetaMathlibExt.TwoDistantPolarized

open List

def evenP (b : List ℕ) : List ℕ := b.filter (fun x => decide (x % 2 = 0))

def oddP (b : List ℕ) : List ℕ := b.filter (fun x => !decide (x % 2 = 0))

def polyParts (b : List ℕ) : List ℕ :=
  fromB (evenP b) ++ Qof (evenP b).length (oddP b)

end MetaMathlibExt.TwoDistantPolarized
