module
public import Def.String.Name.Name
public import Def.String.Prod_ArrayExpr.Expr
@[expose] public section


partial def String.defPathFingerprintExpr (moduleName : String) : Lean.Expr → Lean.Expr
  | .lam n t b bi => .lam n.eraseMacroScopes (String.defPathFingerprintExpr moduleName t) (String.defPathFingerprintExpr moduleName b) bi
  | .forallE n t b bi => .forallE n.eraseMacroScopes (String.defPathFingerprintExpr moduleName t) (String.defPathFingerprintExpr moduleName b) bi
  | .letE n t v b nd => .letE n.eraseMacroScopes (String.defPathFingerprintExpr moduleName t) (String.defPathFingerprintExpr moduleName v) (String.defPathFingerprintExpr moduleName b) nd
  | e@(.app _ _) =>
    let (head, args) := moduleName.defPathAppArgs e
    Lean.mkAppN (String.defPathFingerprintExpr moduleName head) (args.map (String.defPathFingerprintExpr moduleName))
  | .mdata d b => .mdata d (String.defPathFingerprintExpr moduleName b)
  | .proj s i b => .proj s i (String.defPathFingerprintExpr moduleName b)
  | .const n ls => .const (String.defPathNormalizeName moduleName n) ls
  | e => e
