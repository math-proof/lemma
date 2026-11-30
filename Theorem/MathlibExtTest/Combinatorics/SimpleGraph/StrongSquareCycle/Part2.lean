module
public import Def.Combinatorics.SimpleGraph.StrongSquareCycle
public import Lemma.SimpleGraph.StrongSquareCycle
public import Def.MathlibExtTest.Combinatorics.SimpleGraph.StrongSquareCycle


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Combinatorics/SimpleGraph/StrongSquareCycle.lean -/
namespace MathlibExtTest.Combinatorics.SimpleGraph.StrongSquareCycle

example :
    ∃ p : (⊤ : SimpleGraph (Fin 3)).square.Walk 0 0, p.IsHamiltonianCycle := by
  obtain ⟨p, hp, -, -⟩ :=
    (SimpleGraph.StrongSquareCycle (⊤ : SimpleGraph (Fin 3)) 0).mp
      complete_three_hasStrongSquareCycle
  exact ⟨p, hp⟩

end MathlibExtTest.Combinatorics.SimpleGraph.StrongSquareCycle
