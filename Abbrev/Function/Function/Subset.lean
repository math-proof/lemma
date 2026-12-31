module
public import Abbrev.Analysis.Section_3_3
@[expose] public section


namespace Chapter3

/-- Exercise 3.3.8 -/
abbrev Function.inclusion [SetTheory] {X Y:Set} (h: X ⊆ Y) :
    Function X Y := Function.mk_fn (fun x ↦ ⟨ x.val, h x.val x.property ⟩ )

end Chapter3
