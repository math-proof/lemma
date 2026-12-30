module
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Finite.Lattice
public import Structure.v1.Atlas.TheoryOfComputation.code.ContextFree
public import Abbrev.PDA.TypeMax
public import Inductive.ChomskyNormalForm.PDA.Step.mkIn_Step
@[expose] public section


namespace CFGtoPDA

open ChomskyNormalForm ContextFreeGrammar ContextFreeRule in
/-- `StepCount M n c₁ c₂` means the PDA `M` reaches configuration `c₂` from `c₁` in
exactly `n` steps. This is the step-counted refinement of `M.Reaches`. -/
public inductive StepCount (M : PDA T σ γ₁) :
    ℕ → PDA.Config (α := T) (σ := σ) (γ := γ₁) →
    PDA.Config (α := T) (σ := σ) (γ := γ₁) → Prop where
  | refl (c) : StepCount M 0 c c
  | step {n c1 c2 c3} : M.Step c1 c2 → StepCount M n c2 c3 → StepCount M (n + 1) c1 c3

end CFGtoPDA
