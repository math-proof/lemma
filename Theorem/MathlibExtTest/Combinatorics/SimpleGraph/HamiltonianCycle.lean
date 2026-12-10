/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Combinatorics/SimpleGraph/HamiltonianCycle.lean -/
module

public import Lemma.SimpleGraph.HamiltonianCycle

public section

namespace MathlibExtTest.Combinatorics.SimpleGraph.HamiltonianCycle

-- The cyclic listing `0, 1, 2, 0` witnesses a Hamiltonian cycle in the complete graph.
example : (⊤ : SimpleGraph (Fin 3)).IsHamiltonian := by
  apply SimpleGraph.HamiltonianCycle (G := (⊤ : SimpleGraph (Fin 3))) (l := [0, 1, 2, 0])
    (by decide)
  · decide
  · decide
  · decide
  · decide
  · decide

end MathlibExtTest.Combinatorics.SimpleGraph.HamiltonianCycle
