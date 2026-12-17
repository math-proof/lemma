module
public import Mathlib.Tactic
public import Def.Expr.ProdListLevelListExprName
public import Def.Expr.Expr.Name.ListExpr.ListLevel.Expr
@[expose] public section
open Lean


def Expr.mt (type value : Expr) (parity : ℕ := 0) : ℕ × Expr × Expr :=
  let ⟨binders, type⟩ := type.decompose_forallE
  let defaultCount := binders.countP (·.snd.snd == .default)
  let parity :=
    if parity = 0 then
      1 <<< (defaultCount - 1)
    else
      parity
  let index := defaultCount - 1 - parity.log2
  let b := type
  let h_bvar := Expr.bvar index
  let h :=
    let ⟨us, args, lemmaName⟩ := type.decomposeNot
    if lemmaName == default then
      h_bvar
    else
      type.mpr h_bvar us args lemmaName
  let (binders, type, a, mp) :=
    let ⟨h, premise, df⟩ := binders[index]!
    let premise := premise.incDeBruijnIndex index.succ
    let mp :=
      let ⟨us, args, lemmaName⟩ := premise.decomposeNot
      if lemmaName == default then
        id
      else
        fun h => premise.mp h us args lemmaName
    (binders.set index (h, (type.decDeBruijnIndex index.succ).Not, df), premise.Not, premise, mp)
  let telescope := fun lam body =>
    binders.foldl
      (fun body ⟨binderName, binderType, binderInfo⟩ =>
        lam binderName binderType body binderInfo
      )
      body
  -- mt {a b : Prop} (h₁ : a → b) (h₂ : ¬b) : ¬a
  let value := ((Expr.const `mt []).mkApp [
    a,
    b,
    if index > 0 then
      let bvar := ((List.range binders.length).map fun i => (Expr.bvar i))
      let ⟨take, drop⟩ := bvar.splitAt index
      let drop := drop.tail.map fun e => e.incDeBruijnIndex 1
      let ⟨binderName, _, binderInfo⟩ := binders[index]!
      .lam binderName a (value.mkApp ((take ++ drop).reverse ++ [h_bvar])) binderInfo
    else
      value.mkApp ((List.range binders.length).map fun i => (.bvar i)).tail.reverse,
    h
  ])
  (index, (type, mp value).map (telescope Expr.forallE) (telescope .lam))
