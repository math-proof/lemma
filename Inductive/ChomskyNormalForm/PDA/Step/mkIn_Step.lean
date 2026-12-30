module
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Finite.Lattice
public import Structure.v1.Atlas.TheoryOfComputation.code.ContextFree
public import Abbrev.PDA.TypeMax
@[expose] public section


namespace ChomskyNormalForm.PDA

variable {α : Type u} {σ : Type v} {γ : Type w}

variable (M : PDA α σ γ)

/-- One step of the PDA: read (optionally) an input symbol `a`, pop (optionally)
`pop` from the top of the stack, transition to `q'`, and push (optionally) `push`
on top of the stack. -/
public inductive Step : Config (α := α) (σ := σ) (γ := γ) →
    Config (α := α) (σ := σ) (γ := γ) → Prop where
  | mk (q q' : σ) (a : Option α) (pop : Option γ) (push : Option γ)
      (input : List α) (stack : List γ) :
    (q', push) ∈ M.step q a pop →
    Step
      (q, a.toList ++ input, pop.toList ++ stack)
      (q', input, push.toList ++ stack)

end ChomskyNormalForm.PDA
