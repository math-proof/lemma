module
public import Def.Expr.ProdNat_Expr.Bool.Bool.Nat.Expr
@[expose] public section
open Lean


def Expr.mpr (type value : Expr) (parity : ℕ := 0) (and : Bool := false) : ℕ × Expr × Expr := Expr.mp type value parity true and

def Expr.disjunction (type value : Expr) (parity : ℕ := 0) (left : Bool := true) : ℕ × Expr × Expr :=
  let ⟨binders, type⟩ := type.decompose_forallE
  let defaultCount := binders.countP (·.snd.snd == .default)
  let parity :=
    if parity = 0 then
      1 <<< (defaultCount - 1)
    else
      parity
  let index := defaultCount - 1 - parity.log2
  let ⟨h, given, info⟩ := binders[index]!
  let ⟨inl, inr⟩ : Expr × Expr:=
    if let .app (.app (.const `Or _) a) b := given then
      ⟨a, b⟩
    else
      panic! "disjunction not found"
  let binders := binders.set index ⟨h, if left then inl else inr, info⟩
  let telescope := fun lam body =>
    binders.foldl
      (fun body ⟨binderName, binderType, binderInfo⟩ =>
        lam binderName binderType body binderInfo
      )
      body
  let h_bvar := .bvar index
  let intro := if left then `Or.inl else `Or.inr
  let value : Expr :=
    if index > 0 then
      let bvar := (List.range binders.length).map fun i => (Expr.bvar i)
      let ⟨take, drop⟩ := bvar.splitAt index
      let drop := drop.tail.map fun e => e.incDeBruijnIndex 1
      let ⟨binderName, type, binderInfo⟩ := binders[index]!
      Expr.lam binderName type (value.mkApp ((take ++ drop).reverse ++ [h_bvar])) binderInfo
    else
      let args := ((List.range binders.length).map fun i => (.bvar i))
      let args := args.set index ((Expr.const intro []).mkApp [inl.incDeBruijnIndex 1, inr.incDeBruijnIndex 1, h_bvar])
      value.mkApp args.reverse
  (index, (type, value).map (telescope Expr.forallE) (telescope .lam))
