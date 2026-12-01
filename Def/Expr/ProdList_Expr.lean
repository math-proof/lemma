module

public import Structure.Tactic.Attr.Basic

@[expose] public section

/-- Peel nested `Filter.Eventually` (`∀ᵐ`) wrappers. Layers are outer-first; core is the innermost body. -/
partial def Lean.Expr.decomposeEventually : Lean.Expr → List EventuallyLayer × Lean.Expr
  | .app (.app (.app (.const `Filter.Eventually us) α) (.lam binderName binderType body binderInfo)) f =>
    let ⟨layers, core⟩ := body.decomposeEventually
    (⟨us, α, binderName, binderType, binderInfo, f⟩ :: layers, core)
  | e =>
    ([], e)
