module
public import Def.GradSugar.TermElabMExpr.Term.Term.Ident
public meta section


syntax:max (name := gradSugar) "∇[" ident "] " term:67 : term

elab_rules : term
  | `(∇[$x:ident] $body) => GradSugar.elabGrad x body ⟨x.raw⟩

/-- `∇[θ = θ₀] expr`: the gradient of `expr` with respect to `θ`, evaluated at `θ₀`. -/
syntax:max (name := gradAtSugar) "∇[" ident " = " term "] " term:67 : term

elab_rules : term
  | `(∇[$x:ident = $p] $body) => GradSugar.elabGrad x body p
