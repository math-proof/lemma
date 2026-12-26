module
public import Def.v1.Atlas.BooleanFunctions.code.UniqueGames.Part3
@[expose] public section


namespace UniqueGames

section

variable {X : Type*} [DecidableEq X] [Fintype X] {k : ℕ}

instance (game : NonBipartiteUniqueGame X k) (A : X → Fin k) (e : X × X) :
    Decidable (game.edgeSatisfiedBy A e) :=
  inferInstanceAs (Decidable (_ = _))

end

end UniqueGames
