module
public import Def.ListEventuallyLayer.Expr.Bool.Expr.ListLevel.Expr

@[expose] public section

open Lean in
def Expr.mp (type value : Expr) (parity : ℕ := 0) (reverse : Bool := false) (and : Bool := false) : ℕ × Expr × Expr :=
  let ⟨binders, type⟩ := type.decompose_forallE
  let deBruijn := (binders.zipParity parity .instImplicit).zipIdx.filterMap fun ⟨⟨bit, _⟩, deBruijn⟩ => if bit then some deBruijn else none
  let decDeBruijnIndex := fun type => deBruijn.foldr (fun deBruijn type => type.decDeBruijnIndex 1 deBruijn) type
  let type := decDeBruijnIndex type
  let binders := deBruijn.foldr
    (fun deBruijn binders =>
      let ⟨lowerPart, higherPart⟩ := binders.splitAt deBruijn
      let lowerPart := lowerPart.map fun ⟨binderName, binderType, binderInfo⟩ => ⟨binderName, binderType.decDeBruijnIndex 1, binderInfo⟩
      lowerPart ++ higherPart.tail
    )
    binders
  let ⟨layers, core⟩ := type.decomposeEventually
  let ⟨us, lhs, rhs⟩ := core.decomposeIff
  let ⟨given, imply, mp⟩ := if reverse then (rhs, lhs.incDeBruijnIndex 1, `Iff.mpr) else (lhs, rhs.incDeBruijnIndex 1, `Iff.mp)
  let nLayers := layers.length
  let binders : List (Name × Expr × BinderInfo) := binders.zipIdx.map fun ⟨⟨binderName, binderType, binderInfo⟩, deBruijn⟩ =>
    (binderName, binderType, (if binderInfo == .default && given.containsBVar (deBruijn + nLayers) then .implicit else binderInfo))
  let telescope := fun lam body =>
    binders.foldl
      (fun body ⟨binderName, binderType, binderInfo⟩ =>
        lam binderName binderType body binderInfo
      )
      body
  let binderArgs := ((List.range binders.length).map fun i => Expr.bvar i).reverse
  let hThm :=
    if parity > 0 then
      let ⟨_, intro⟩ := value.decompose_lam []
      let ⟨_, mp, mpr⟩ := intro.decomposeIff
      let mp := if reverse then mpr else mp
      decDeBruijnIndex mp
    else
      value.mkApp binderArgs
  if !layers.isEmpty then
    if parity > 0 then
      panic! "mp/mpr Eventually peeling does not support parity > 0 yet"
    else
      let givenCore := if reverse then rhs else lhs
      let implyCore := if reverse then lhs else rhs
      let impCore := Expr.forallE `h givenCore (implyCore.incDeBruijnIndex 1) .default
      let typeBody := layers.wrapEventually impCore
      let valueBody := layers.buildEventuallyMp hThm us lhs rhs reverse
      (
        binders.countP (·.snd.snd == .default),
        (typeBody, valueBody).map (telescope Expr.forallE) (telescope .lam)
      )
  else
    let value :=
      if parity > 0 then
        hThm
      else
        (Expr.const mp us).mkApp [lhs, rhs, hThm]
    let ⟨h_curr, h_next⟩ := if and then ⟨[given], []⟩ else given.decomposeAnd
    let h_name := (List.range h_curr.length).map fun i => .str default ("h" ++ i.toSubscriptString)
    let pNameType := h_name.zip h_curr
    let ⟨h₀, h₀Type⟩ := pNameType.head!
    let pNameType := pNameType.tail
    let size := h_curr.length
    let deBruijn := (List.range size).drop 1
    let bvar := (deBruijn.reverse.zip (h_curr.zip h_next)).foldr
      (fun ⟨deBruijn, h_curr, h_next⟩ bvar =>
        (Expr.const `And.intro us).mkApp [
          h_curr.incDeBruijnIndex size,
          h_next.incDeBruijnIndex size,
          .bvar deBruijn,
          bvar
        ]
      )
      (.bvar 0)
    let imply := pNameType.foldr (fun ⟨name, type⟩ imply => (Expr.forallE name type imply .default).incDeBruijnIndex 1) imply
    let value := Expr.app (value.incDeBruijnIndex size) bvar
    let value := (deBruijn.zip pNameType).foldr (fun ⟨deBruijn, name, type⟩ value => (.lam name (type.incDeBruijnIndex deBruijn) value .default)) value
    (
      binders.countP (·.snd.snd == .default),
      (.forallE h₀ h₀Type imply .default, .lam h₀ h₀Type value .default).map (telescope Expr.forallE) (telescope .lam)
    )
