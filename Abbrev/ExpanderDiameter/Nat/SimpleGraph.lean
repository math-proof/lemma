module
public import Mathlib.Combinatorics.SimpleGraph.Diam
@[expose] public section


namespace ExpanderDiameter

noncomputable abbrev diameter {V : Type*} (G : SimpleGraph V) : ℕ := G.diam

end ExpanderDiameter
