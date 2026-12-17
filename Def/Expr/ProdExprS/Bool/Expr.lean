module
public import Def.Lean.Meta.Expr
public import Def.Expr.ProdListProdName_Expr.ListProdName_Expr
@[expose] public section
open Lean


/--
Given a theorem `value : ∀ binders, (have/let …); A ∧ B`, produce the projected
theorem `∀ binders, (have/let …); A` (`left = true`) or `… B` (`left = false`),
proved by the anonymous projection `.1` / `.2`. The statement's term-level
`have`/`let` bindings are preserved in the generated type.
-/
def Expr.andProj (type value : Expr) (left : Bool) : Expr × Expr :=
  let (binders, rest) := type.decompose_forallE
  let (lets, concl) := rest.decompose_letE
  let (a, b) :=
    match concl with
    | .app (.app (.const ``And _) a) b => (a, b)
    | _ => panic! "And projection expects a conjunctive conclusion `A ∧ B`"
  let projected := if left then a else b
  let withLets :=
    lets.foldl (fun body ⟨name, ty, val⟩ => Expr.letE name ty val body false) projected
  let typeTelescope :=
    binders.foldl (fun body ⟨name, ty, bi⟩ => Expr.forallE name ty body bi) withLets
  let args := (List.range binders.length).map Expr.bvar |>.reverse
  let applied := value.mkApp args
  let proj := Expr.proj ``And (if left then 0 else 1) applied
  let valueTelescope :=
    binders.foldl (fun body ⟨name, ty, bi⟩ => Expr.lam name ty body bi) proj
  (typeTelescope, valueTelescope)
