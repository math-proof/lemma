module
public import Lean
@[expose] public section


/-- Split an application and erase only compiler-inserted panic locations. -/
def String.defPathAppArgs (moduleName : String) (e : Lean.Expr) : Lean.Expr × Array Lean.Expr :=
  let head := e.getAppFn
  let args := e.getAppArgs
  let locationIndex :=
    if head.isConstOf `panicWithPosWithDecl && args.size == 7 then some 4
    else if head.isConstOf `panicWithPos && args.size == 6 then some 3
    else none
  let args := match locationIndex with
    | some i =>
      let isPosition (pos : Lean.Expr) :=
        pos.rawNatLit?.isSome ||
          (pos.getAppFn.isConstOf `OfNat.ofNat && pos.getAppNumArgs == 3 &&
            pos.getAppArgs[0]!.isConstOf `Nat &&
            pos.getAppArgs[1]!.rawNatLit?.isSome &&
            pos.getAppArgs[2]!.getAppFn.isConstOf `instOfNatNat)
      if args[2]! == Lean.Expr.lit (.strVal moduleName) &&
          isPosition args[i]! && isPosition args[i + 1]! then
        args.set! 2 (.lit (.strVal "")) |>.set! i (.lit (.natVal 0)) |>.set! (i + 1) (.lit (.natVal 0))
      else args
    | none => args
  (head, args)
