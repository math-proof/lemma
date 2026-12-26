module
public import Def.v1.Atlas.ProbabilisticMethodsInCombinatorics.code.Chapter6.NonnegDependence
@[expose] public section


namespace NonnegDependence

section

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]

/-- Decidability of `extendsMatching`, by reducing to a finite conjunction over the edges of `F`. -/
instance decidableExtendsMatching (f : X ↪ Y) (F : Matching X Y) :
    Decidable (extendsMatching f F) :=
  inferInstanceAs (Decidable (∀ e ∈ F.edges, f e.1 = e.2))

end

end NonnegDependence
