module
public import Abbrev.Combinatorics.Matching.GaleShapley
@[expose] public section


namespace MathlibExt.Combinatorics.Matching.GaleShapley

/-- Preferences of `M` over `W`. -/
abbrev MPrefs (M W : Type*) := M → StrictTotalOrder W

/-- Preferences of `W` over `M`. -/
abbrev WPrefs (M W : Type*) := W → StrictTotalOrder M

/-- A perfect matching as an equivalence between the two sides. -/
abbrev PerfectMatching (M W : Type*) := M ≃ W

end MathlibExt.Combinatorics.Matching.GaleShapley
