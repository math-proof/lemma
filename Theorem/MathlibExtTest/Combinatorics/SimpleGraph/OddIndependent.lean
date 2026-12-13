/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Combinatorics/SimpleGraph/OddIndependent.lean -/
module

public import Def.Combinatorics.SimpleGraph.OddIndependent
public import Lemma.SimpleGraph.OddIndependent
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Odd independent set tests

Checks the empty/singleton theorems and separates independence from the
parity condition on the three-vertex path.
-/

public section

open SimpleGraph


/-- Empty and singleton sanity checks for odd independence. -/
example : (pathGraph 3).IsOddIndependent ∅ :=
  (pathGraph 3).isOddIndependent_empty

example (a : Fin 3) : (pathGraph 3).IsOddIndependent {a} :=
  (pathGraph 3).isOddIndependent_singleton (a := a)

