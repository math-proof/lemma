module
public import Abbrev.PosintDecimal.Digit.Nat
@[expose] public section


namespace AppendixB

abbrev PosintDecimal.carry (p q:PosintDecimal) : ℕ → ℕ := Nat.rec 0 (fun i ε ↦ if ((p.digit i:ℕ) + (q.digit i:ℕ) + ε) < 10 then 0 else 1)

end AppendixB
