module
public import Structure.Analysis.Section_5_1
@[expose] public section


namespace Chapter5

abbrev Sequence.BoundedBy (a:Sequence) (M:ℚ) : Prop := ∀ n, |a.seq n| ≤ M

end Chapter5
