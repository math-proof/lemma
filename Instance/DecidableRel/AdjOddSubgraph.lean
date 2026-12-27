module
public import Def.StatisticalMechanics.Code.Sharpness.RandomCurrent.Part5
@[expose] public section


namespace StatMech.Sharpness

section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

instance decidableRel_oddSubgraph (n : Current V) :
    DecidableRel (oddSubgraph G n).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ Odd (n s(x, y))))

end

end StatMech.Sharpness
