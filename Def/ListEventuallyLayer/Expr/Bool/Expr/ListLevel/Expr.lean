module

public import Mathlib.Tactic
public import Def.ListEventuallyLayer.Expr.Expr
public import Def.Expr.Expr.Nat

@[expose] public section

open Lean
open Lean.Meta

/--
`hAeIff` proves `wrapEventually layers (Iff …)`.
Proof of `wrapEventually layers (Imp)` via nested `Filter.Eventually.mono`.
Uses `Iff` projections at the core, and `incDeBruijnIndex 1 1` when crossing each `(x,hx)` pair
so remaining Eventually-bvars stay aligned.
-/
def List.buildEventuallyMp (layers : List EventuallyLayer) (hAeIff : Lean.Expr)
    (usIff : List Level) (lhs rhs : Lean.Expr) (reverse : Bool) : Lean.Expr :=
  let iffCore := (Lean.Expr.const `Iff usIff).mkApp [lhs, rhs]
  let given := if reverse then rhs else lhs
  let imply := (if reverse then lhs else rhs).incDeBruijnIndex 1
  let impCore := Lean.Expr.forallE `h given imply .default
  let mpIdx : Nat := if reverse then 1 else 0
  -- `shift` = how many (x,hx) pairs we have crossed; remaining Eventually-relative exprs
  -- are adjusted with repeated `incDeBruijnIndex 1 1`.
  let adjust (e : Lean.Expr) (pairs : Nat) : Lean.Expr :=
    (List.range pairs).foldl (fun e _ => e.incDeBruijnIndex 1 1) e
  let rec go (rest : List EventuallyLayer) (h : Lean.Expr) (pairs : Nat) : Lean.Expr :=
    match rest with
    | [] =>
      .proj ``Iff mpIdx h
    | layer :: rest' =>
      let iffU := adjust iffCore pairs
      let impU := adjust impCore pairs
      let pBody := rest'.wrapEventually iffU
      let qBody := rest'.wrapEventually impU
      -- also adjust layer α/f/binderType for surrounding pairs
      let α := adjust layer.α pairs
      let binderType := adjust layer.binderType pairs
      let f := adjust layer.f pairs
      let pPred := Lean.Expr.lam layer.binderName binderType pBody layer.binderInfo
      let qPred := Lean.Expr.lam layer.binderName binderType qBody layer.binderInfo
      let inner := go rest' (.bvar 0) (pairs + 1)
      let hq :=
        Lean.Expr.lam layer.binderName binderType
          (Lean.Expr.lam `hx pBody inner .default)
          layer.binderInfo
      (Lean.Expr.const `Filter.Eventually.mono layer.us).mkApp [
        α, pPred, qPred, f, h, hq
      ]
  go layers hAeIff 0
