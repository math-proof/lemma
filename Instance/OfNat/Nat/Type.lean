module
public import Notation.Analysis.Section_2_1
public import Abbrev.Analysis.Section_3_1.Part4
@[expose] public section


namespace Chapter2

instance Nat.instOfNat {n:_root_.Nat} : OfNat Nat n where
  ofNat := _root_.Nat.rec 0 (fun _ n ↦ n++) n

end Chapter2
namespace Chapter3

section

variable [SetTheory]

instance SetTheory.Set.instOfNat {n:ℕ} : OfNat Nat n where
  ofNat := nat_equiv n

end

end Chapter3
