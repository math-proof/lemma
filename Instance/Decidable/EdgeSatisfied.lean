module
public import Def.v1.Atlas.BooleanFunctions.code.UniqueGames.Part6
@[expose] public section


namespace UniqueGames

section

variable {X : Type*} [DecidableEq X] [Fintype X] {k : ℕ}

instance {V : Type*} {W : Type*} {k l : ℕ}
    (game : LabelCover V W k l) (labeling : LabelCover.Labeling V W k l)
    (v : V) (w : W) :
    Decidable (game.edgeSatisfied labeling v w) :=
  inferInstanceAs (Decidable (_ = _))

end

end UniqueGames
