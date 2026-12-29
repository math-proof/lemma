module
public import Abbrev.Combinatorics.Matching.GaleShapley
@[expose] public section


namespace MathlibExt.Combinatorics.Matching.GaleShapley

/-- Preferences of `M` over `W`. -/
abbrev MPrefs (M W : Type*) := M → StrictTotalOrder W

end MathlibExt.Combinatorics.Matching.GaleShapley
