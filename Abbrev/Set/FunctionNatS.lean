module
public import Abbrev.Analysis.Section_3_3
@[expose] public section


namespace Chapter3

/-- Example 3.3.14 -/
abbrev SetTheory.Set.f_3_3_14 [SetTheory] : Function Nat Nat := Function.mk_fn (fun x ↦ (2*x:ℕ))

abbrev SetTheory.Set.g_3_3_14 [SetTheory] : Function Nat Nat := Function.mk_fn (fun x ↦ (x+3:ℕ))

end Chapter3
