module
public import Lean
public import Def.String.Name.Name
@[expose] public section

partial def String.defPathFingerprintExpr (moduleName : String) : Lean.Expr → Lean.Expr
  | .lam n t b bi => .lam n.eraseMacroScopes (String.defPathFingerprintExpr moduleName t) (String.defPathFingerprintExpr moduleName b) bi
  | .forallE n t b bi => .forallE n.eraseMacroScopes (String.defPathFingerprintExpr moduleName t) (String.defPathFingerprintExpr moduleName b) bi
  | .letE n t v b nd => .letE n.eraseMacroScopes (String.defPathFingerprintExpr moduleName t) (String.defPathFingerprintExpr moduleName v) (String.defPathFingerprintExpr moduleName b) nd
  | e@(.app _ _) =>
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
    Lean.mkAppN (String.defPathFingerprintExpr moduleName head) (args.map (String.defPathFingerprintExpr moduleName))
  | .mdata d b => .mdata d (String.defPathFingerprintExpr moduleName b)
  | .proj s i b => .proj s i (String.defPathFingerprintExpr moduleName b)
  | .const n ls => .const (String.defPathNormalizeName moduleName n) ls
  | e => e
