module
public import Def.Tactic.Attr.Basic
public import Def.Expr.Expr.Bool.Expr.Nat
public import Def.Expr.Expr.Bool
@[expose] public section
open Lean


def Expr.cast (type value : Expr) (parity : ℕ := 0) (comm : Bool := false) : List (Bool × Expr) × Expr × Expr :=
  let ⟨binders, type⟩ := type.decompose_forallE
  let value := value.mkApp ((List.range binders.length).map fun i => .bvar i).reverse
  let ⟨type, cast⟩ := type.decompose (Expr.cast.type (value := value) (comm := comm)) (Expr.cast.value (comm := comm))
  let binders := binders.zipParity parity
  let telescope := fun localBinders lam body =>
    binders.foldl
      (fun body ⟨comm, binderName, binderType, binderInfo⟩ => lam binderName (if comm then binderType.comm else binderType) body binderInfo)
      (localBinders.foldl
        (fun body ⟨declName, type, deBruijn⟩ =>
          let type := type.incDeBruijnIndex (deBruijn + 1)
          .letE declName type (.app type.comm.symm (.bvar deBruijn)) ((body.incDeBruijnIndex 1).setDeBruijnIndex (deBruijn + 1) 0) false
        )
        body
      )
  let valueBinders := binders.zipIdx.filterMap fun ⟨⟨comm, binderName, binderType, _⟩, deBruijn⟩ => if comm then some (binderName, binderType, deBruijn) else none
  (
    binders.filterMap fun ⟨comm, _, binderType, binderInfo⟩ => if binderInfo == .default then some ⟨comm, binderType⟩ else none,
    (type, .app cast value).map
      (telescope (valueBinders.filterMap fun args@⟨_, _, deBruijn⟩ => if type.containsBVar deBruijn then some args else none) Expr.forallE)
      (telescope valueBinders .lam)
  )
