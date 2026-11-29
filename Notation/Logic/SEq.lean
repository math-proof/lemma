module

public import Mathlib.Tactic
public import Def.Logic.SEq

public section

open Lean Elab Term Meta

/-- `a ≃ b` is `SEq a b`. When the family is not inferable from the operands (`a b : Fin n → α`),
it is recovered from the `SEq.Family` instances of their types: `Fin n → α` is registered as the
family `fun k => Fin k → α` at index `n`. Both paths build the same `SEq` application. -/
syntax:50 (name := termSEq) term:50 " ≃ " term:51 : term

@[term_elab termSEq] meta def elabTermSEq : TermElab := fun stx _ => do
  let a := stx[0]
  let b := stx[2]
  let s ← Term.saveState
  let plain? ← try
      let ea ← elabTerm a none
      let eb ← elabTerm b none
      let e ← mkAppM ``SEq #[ea, eb]
      let args := e.getAppArgs
      if args.size > 1 && args[1]!.isMVar then pure none else pure (some e)
    catch _ => pure none
  match plain? with
  | some e => return e
  | none =>
    Term.SavedState.restore s
    let ea ← elabTerm a none
    let eb ← elabTerm b none
    let ta ← inferType ea
    let tb ← inferType eb
    let fa ← synthInstance (mkApp (← mkConstWithFreshMVarLevels ``SEq.Family) ta)
    let fb ← synthInstance (mkApp (← mkConstWithFreshMVarLevels ``SEq.Family) tb)
    let iota ← withTransparency .all <| whnf (mkProj ``SEq.Family 0 fa)
    let fam ← withTransparency .all <| whnf (mkProj ``SEq.Family 1 fa)
    let na ← withTransparency .all <| whnf (mkProj ``SEq.Family 2 fa)
    let nb ← withTransparency .all <| whnf (mkProj ``SEq.Family 2 fb)
    let e ← mkAppOptM ``SEq #[some iota, some fam, some na, some nb, some ea, some eb]
    synthesizeSyntheticMVarsNoPostponing
    return e
