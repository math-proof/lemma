module
@[expose] public section


namespace ChomskyNormalForm.PDA

/-- An *instantaneous configuration* of a PDA: a triple `(q, input, stack)`
recording the current state, the remaining input to be read, and the current
stack contents (top at the head of the list). -/
abbrev Config {α : Type u} {σ : Type v} {γ : Type w} := σ × List α × List γ

end ChomskyNormalForm.PDA
