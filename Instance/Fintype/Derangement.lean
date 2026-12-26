module
public import Def.Combinatorics.Enumerative.InclusionExclusion1.Part2
@[expose] public section


namespace AlgebraicCombinatorics.InclusionExclusion

instance {α : Type*} [DecidableEq α] [Fintype α] : Fintype (Derangement α) :=
  Subtype.fintype _

end AlgebraicCombinatorics.InclusionExclusion
