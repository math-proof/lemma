module
public import Mathlib
@[expose] public section


namespace P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T8MellinGammaPartialZeta

open _root_.NumberField in
open scoped nonZeroDivisors in
abbrev gapsw80_t8_nonzeroIdeal (K : Type) [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Type :=
  {a : K // a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ∧ a ≠ 0}

end P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T8MellinGammaPartialZeta
