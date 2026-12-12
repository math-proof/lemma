/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Combinatorics/SimpleGraph/Bridgeless.lean -/
module

public import Def.Combinatorics.SimpleGraph.Bridgeless
public import Lemma.SimpleGraph.Bridgeless

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- An edgeless graph is bridgeless. -/
example (h : G.edgeSet = ∅) : G.IsBridgeless := by
  intro e he
  rw [h, Set.mem_empty_iff_false] at he
  exact he.elim

example (V : Type*) : (⊥ : SimpleGraph V).IsBridgeless :=
  SimpleGraph.Bridgeless.isBridgeless_bot (V := V)

example {V : Type*} {G : SimpleGraph V} (h : G.IsBridgeless) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : ¬ G.IsBridge e :=
  SimpleGraph.Bridgeless.not_isBridge h he

example {V : Type*} {G : SimpleGraph V} (h : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    G.IsBridgeless :=
  SimpleGraph.Bridgeless.mk h

example {V : Type*} {G : SimpleGraph V} :
    G.IsBridgeless ↔ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e :=
  SimpleGraph.Bridgeless

end SimpleGraph
