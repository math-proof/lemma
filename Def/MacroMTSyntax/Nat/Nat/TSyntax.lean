module
@[expose] public section
open Lean in


/-- Projection `x.2.2.1` for binder index `i` of `n` in a right-nested product. -/
meta def mkSupProj (x : TSyntax `ident) (n i : Nat) : MacroM (TSyntax `term) := do
  let mut p : TSyntax `term := ⟨x.raw⟩
  if i = n - 1 then
    for _ in List.range i do
      p ← `($p.2)
    pure p
  else
    for _ in List.range i do
      p ← `($p.2)
    `($p.1)
