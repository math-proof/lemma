module
public import Def.Lean.Meta.Expr
@[expose] public section
open Lean
open Lean.Meta


def Expr.substNat (type value : Expr) (lit : Nat := 1) : MetaM (Expr × Expr) := do
  forallTelescope type fun args body => do
    let some (_, _, oneExpr) := body.findOfNatLit lit |
      throwError "subst: no OfNat literal {lit} found in the theorem type"
    let oneType ← inferType oneExpr
    withLocalDecl `n BinderInfo.implicit oneType fun n => do
      let body' :=
        if lit == 1 && (body.findOfNatLitInConstArg lit `List.Vector.repeat).isSome then
          body.replaceOfNatLitInConstArg lit `List.Vector.repeat n
            |>.replaceOfNatLitAsHMulLefts lit n
        else if lit == 1 && (body.findOfNatLitInConstArg lit `Tensor.repeat).isSome then
          body.replaceOfNatLitInConstArg lit `Tensor.repeat n
            |>.replaceOfNatLitAsHMulLefts lit n
        else if oneType.isNumericType then
          body.replaceAllExpr n oneExpr
        else
          body.replaceExpr n oneExpr |>.1
      let ⟨binders, _⟩ := type.decompose_forallE
      let insertIdx :=
        binders.map (·.2.2) |>.reverse |>.findIdx? (· == .default) |>.getD args.size
      let oneExpr' ← instantiateMVars oneExpr
      let u ← getLevel oneType
      let hType := mkAppN (mkConst ``Eq [u]) #[oneType, n, oneExpr']
      withLocalDecl `h BinderInfo.default hType fun h => do
        let motive ← mkLambdaFVars #[n] body'
        let pr := value.mkApp args.toList
        let symm := mkAppN (mkConst ``Eq.symm [u]) #[oneType, n, oneExpr', h]
        let proofBody := mkAppN (mkConst ``Eq.subst [u]) #[oneType, motive, oneExpr', n, symm, pr]
        let before := args.take insertIdx
        let after := args.drop insertIdx
        let allArgs := before.push n |>.push h |>.append after
        let type' ← mkForallFVars allArgs body'
        let value' ← mkLambdaFVars allArgs proofBody
        return (← instantiateMVars type', ← instantiateMVars value')
