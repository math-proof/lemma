module
public import Abbrev.Analysis.Section_3_1_api
@[expose] public section


namespace Chapter3

/-- Indexed intersection -/
noncomputable abbrev SetTheory.Set.nonempty_choose [SetTheory] {I:Set} (hI: I ≠ ∅) : I :=
  ⟨(nonempty_def hI).choose, (nonempty_def hI).choose_spec⟩

end Chapter3
