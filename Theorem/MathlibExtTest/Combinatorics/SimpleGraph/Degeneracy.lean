/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Combinatorics/SimpleGraph/Degeneracy.lean -/
module

public import Def.Combinatorics.SimpleGraph.Degeneracy
public import Lemma.SimpleGraph.Degeneracy

public section

namespace SimpleGraph

example {V : Type*} [Finite V] (U : Set V) : (⊥ : SimpleGraph V).IsDegenerateOn U 0 := by
  intro W hWne _
  obtain ⟨v, hvW⟩ := hWne
  refine ⟨v, hvW, ?_⟩
  simp

example {V : Type*} [Finite V] {G : SimpleGraph V} {U : Set V} {k l : ℕ}
    (h : G.IsDegenerateOn U k) (hkl : k ≤ l) : G.IsDegenerateOn U l :=
  SimpleGraph.Degeneracy h hkl

example {V : Type*} [Finite V] {G : SimpleGraph V} {U : Set V} {k : ℕ}
    (h : G.IsDegenerate k) : G.IsDegenerateOn U k :=
  SimpleGraph.Degeneracy.isDegenerateOn (U := U) h

end SimpleGraph
