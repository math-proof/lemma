module
public import Def.OeisA108081.Prop.ListBool
@[expose] public section


namespace OeisA108081

def FirstCrossingPrefix (E p : List Bool) : Prop :=
  BitBalanced p ∧ (∃ s, E = p ++ [false, false, false] ++ s) ∧
    ∀ q t, E = q ++ [false, false, false] ++ t →
      BitBalanced q → p.length ≤ q.length

end OeisA108081
