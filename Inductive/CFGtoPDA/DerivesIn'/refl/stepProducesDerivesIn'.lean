module
public import Def.v1.Atlas.TheoryOfComputation.code.ContextFree
@[expose] public section


namespace CFGtoPDA

open ChomskyNormalForm ContextFreeGrammar ContextFreeRule in
/-- `DerivesIn' g n γ δ` means `γ ⇒ⁿ δ` in `g`: there is a derivation of length exactly
`n` from `γ` to `δ` using the rules of `g`. -/
public inductive DerivesIn' (g : ContextFreeGrammar T) :
    ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop where
  | refl (γ) : DerivesIn' g 0 γ γ
  | step {n γ δ τ} : g.Produces γ δ → DerivesIn' g n δ τ → DerivesIn' g (n + 1) γ τ

end CFGtoPDA
