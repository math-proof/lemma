module
@[expose] public section
open Lean in


/-- Right-nested product type `T₀ × (T₁ × (⋯ × Tₙ))`, with `_` for untyped slots. -/
meta def mkProdTy (tys : Array (TSyntax `term)) : MacroM (TSyntax `term) := do
  let mut tyProd := tys[tys.size - 1]!
  for i in (List.range (tys.size - 1)).reverse do
    tyProd ← `($(tys[i]!) × $tyProd)
  pure tyProd
