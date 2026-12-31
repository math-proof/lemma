module
public meta import Lean
meta import Syntax.Macro.Command.ElabRules
public meta section
open Lean Meta Elab Term


/-- Elaborate the term in its original context and print its simplified type
as a JSON string prefixed by `TYPE_AT `. -/
syntax (name := typeAtProbe) "typeAt%(" term ")" : term

elab_rules : term <= ?expectedType
  | `(typeAt%($x)) => do
    let e ← elabTerm x ?expectedType
    synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars (← inferType e)
    let mut rules : SimpTheorems := {}
    for name in [``List.set_cons_zero, ``List.set_cons_succ, ``List.getElem_cons_succ,
        ``List.getElem_cons_zero, ``Fin.getElem_fin, ``Nat.mul_one, ``Fin.val_one] do
      rules ← rules.addConst name
    let ctx ← Simp.mkContext (simpTheorems := #[rules])
    let normalized ← ppExpr (← simp ty ctx).1.expr
    IO.println ("TYPE_AT " ++ (toJson normalized.pretty).compress)
    return e
