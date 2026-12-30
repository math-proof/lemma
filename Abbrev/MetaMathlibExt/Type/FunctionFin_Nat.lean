module
public import Def.Combinatorics.Words.LyndonWord.Part8
@[expose] public section


namespace MetaMathlibExt

abbrev WittPrimitiveRootData {r : ℕ} (degree : Fin r → ℕ) :=
  Σ d : {d // d ∈ Nat.divisors (Finset.univ.gcd degree)},
    PrimitiveWordsOfContent (fun i => degree i / d.1)

end MetaMathlibExt
