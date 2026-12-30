module
public import Instance.OfNat.Int.Type
public import Instance.NatCast.Int
public import Instance.Neg.Int
@[expose] public section


namespace Section_4_1

abbrev Int.IsPos (x:Int) : Prop := ∃ (n:ℕ), n > 0 ∧ x = n

abbrev Int.IsNeg (x:Int) : Prop := ∃ (n:ℕ), n > 0 ∧ x = -n

end Section_4_1
