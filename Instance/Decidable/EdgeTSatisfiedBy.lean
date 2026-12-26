module
public import Def.v1.Atlas.BooleanFunctions.code.UniqueGames.Part4
@[expose] public section


namespace UniqueGames

section

variable {X : Type*} [DecidableEq X] [Fintype X] {k : ℕ}

instance (game : NonBipartiteUniqueGame X k) (A : X → Finset (Fin k)) (e : X × X) :
    Decidable (game.edgeTSatisfiedBy A e) :=
  inferInstanceAs (Decidable (∃ a ∈ A e.1, ∃ b ∈ A e.2, game.constraint e.1 e.2 a = b))

end

end UniqueGames
