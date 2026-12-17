module
public import Def.Tactic.Attr.Basic
@[expose] public section
open Lean


def Expr.subst (type value : Expr) (subst : Expr → Expr) (parity : ℕ) : Expr × Expr :=
  let ⟨binders, type⟩ := type.decompose_forallE
  let binders := (binders.zipParity parity).map fun ⟨comm, binderName, binderType, binderInfo⟩ =>
    (binderName, if comm then subst binderType else binderType, binderInfo)
  let telescope := fun lam body =>
    binders.foldl
      (fun body ⟨binderName, binderType, binderInfo⟩ =>
        lam binderName binderType body binderInfo
      )
      body
  (subst type, value.mkApp ((List.range binders.length).map fun i => (.bvar i)).reverse).map (telescope Expr.forallE) (telescope .lam)
