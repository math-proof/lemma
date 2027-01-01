module
public import Def.GradSugar.TermElabMExpr.Term.Term.Ident
public meta section


elab:max (name := gradSugar) "∇[" x:ident "] " body:term:67 : term =>
  GradSugar.elabGrad x body ⟨x.raw⟩

/-- `∇[θ = θ₀] expr`: the gradient of `expr` with respect to `θ`, evaluated at `θ₀`. -/
elab:max (name := gradAtSugar) "∇[" x:ident " = " p:term "] " body:term:67 : term =>
  GradSugar.elabGrad x body p
