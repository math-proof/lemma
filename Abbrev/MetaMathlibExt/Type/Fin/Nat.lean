module
public import Abbrev.Combinatorics.Enumerative.LuckyParkingFunctions
@[expose] public section


namespace MetaMathlibExt

abbrev Fiber (n : ℕ) (i0 : Fin n) := { a : Park n // a.1 i0 = i0 }

end MetaMathlibExt
