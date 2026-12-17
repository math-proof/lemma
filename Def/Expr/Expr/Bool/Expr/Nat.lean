module
public import Def.Lean.Meta.Expr
public import Def.Expr.ProdListLevel_Expr
@[expose] public section
open Lean


def Expr.cast.type (deBruijn : Nat) (type value : Expr) (comm : Bool := false) : Expr :=
  let (us, α, Vector, n, m, a, b) := Expr.cast.extract type
  let (u, v) :=
    match us with
    | [u, v] => (u, v)
    | _ => panic! s!"Expected exactly two universe levels in SEq, but got {us}"
  let hn := (Expr.const `Eq [u]).mkApp [α, n, m]
  let heq := (Expr.const `HEq [v]).mkApp [Vector.mkApp [n], a, Vector.mkApp [m], b]
  let hn := (Expr.const `And.left []).mkApp [hn, heq, if deBruijn == 0 then value else value.incDeBruijnIndex deBruijn]
  let hn :=
    if comm then
      (Expr.const `Eq.symm [u]).mkApp [α, n, m, hn]
    else
      hn
  let A := Vector.mkApp [n]
  let B := Vector.mkApp [m]
  let congrArg := (Expr.const `congrArg [u, v.succ]).mkApp ([α, .sort v] ++ (if comm then [m, n] else [n, m]) ++ [Vector, hn])
  (Expr.const `Eq [v]).mkApp
    (if comm then
      [A, a, (Expr.const `cast [v]).mkApp [B, A, congrArg, b]]
    else
      [B, (Expr.const `cast [v]).mkApp [A, B, congrArg, a], b])
