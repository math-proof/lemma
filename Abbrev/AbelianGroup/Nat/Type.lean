module
public import Def.GroupTheory.TwoPowerRank.Part2
@[expose] public section


namespace AbelianGroup

/-- The `4`-rank is the `F₂`-dimension of `2A / 4A`. -/
noncomputable abbrev fourRank (A : Type*) [AddCommGroup A] [Finite A] : ℕ :=
  higherTwoPowerRank A 2 (by norm_num)

end AbelianGroup
