module

public import Mathlib.Tactic
public import Def.ListString.OptionListString.String
public import Def.ListString.Name.Nat.Bool
public import Def.Expr.ProdNat_Expr.Nat.Expr
public import Def.Expr.ProdExprS.Expr
public import Def.Name.CoreMBool
public import Def.ListString.Name
public import Def.ListString.ProdListSString
public import Def.Expr.ProdExprS.Bool.Expr
public import Def.Name.Name.Bool.ListString
public import Def.Expr.ProdExprS.Nat.FunctionExprS.Expr
public import Def.Expr.MetaMProdExprS.Nat.Expr
public import Def.ListChar.ListChar
public import Def.Expr.ProdListProdBool_Expr.Bool.Nat.Expr
public import Def.Data.Prod.Prod
public import Def.Lean.Expr.Parser
public import Def.ListString.ListString.ListBool
public import Def.Expr.ProdListProdBool_Expr.Nat.Expr.Expr
public import Def.Expr.ProdNat_Expr.Bool.Nat.Expr

@[expose] public section

open Lean Lean.Meta

instance : ToString Lean.Expr where
  toString e := e.dbgToString

instance : ToString Lean.BinderInfo where
  toString
    | .default => "default"
    | .implicit => "implicit"
    | .strictImplicit => "strictImplicit"
    | .instImplicit => "instImplicit"



def Expr.comm' (type value : Lean.Expr) (parity : ℕ := 0) : CoreM (List (Bool × Lean.Expr) × Lean.Expr × Lean.Expr) := do
  let ⟨binders, type⟩ := type.decompose_forallE
  let binders := binders.zipParity parity
  let ⟨type, symm⟩ := type.decompose (fun _ => .comm) .symm
  let telescope := fun localBinders lam hint body => do
    let mut body := body
    let mut context := binders.map fun ⟨_, binderName, binderType, _⟩ => (binderName, binderType)
    body.println context s!"prior {hint}"
    for ⟨declName, type, deBruijn⟩ in localBinders do
        let type := type.incDeBruijnIndex (deBruijn + 1)
        let declName :=
          match declName with
          | .str pre name => Name.str pre (name ++ "'")
          | _ => declName
        body := body.incDeBruijnIndex 1
        body := body.setDeBruijnIndex (deBruijn + 1) 0
        context := ⟨declName, type⟩ :: context
        body := .letE declName type (.app type.comm.symm (.bvar deBruijn)) body false
        body.println context hint
    body := binders.foldl (fun body ⟨comm, binderName, binderType, binderInfo⟩ => lam binderName (if comm then binderType.comm else binderType) body binderInfo) body
    body.println [] s!"final {hint}"
    return body
  let valueBinders := binders.zipIdx.filterMap fun ⟨⟨comm, binderName, binderType, _⟩, deBruijn⟩ => if comm then some (binderName, binderType, deBruijn) else none
  let (type, value) ← (type, .app symm (value.mkApp ((List.range binders.length).map fun i => .bvar i).reverse)).mapM
    (telescope (valueBinders.filterMap fun args@⟨_, _, deBruijn⟩ => if type.containsBVar deBruijn then some args else none) Expr.forallE "type")
    (telescope valueBinders .lam "value")
  return (
    binders.filterMap fun ⟨comm, _, binderType, binderInfo⟩ => if binderInfo == .default then some ⟨comm, binderType⟩ else none,
    type, value
  )


/-- One `Filter.Eventually` layer peeled from a type (outer → inner). -/

def Expr.mp' (type value : Lean.Expr) (parity : ℕ := 0) (reverse : Bool := false) (and : Bool := false) : CoreM (ℕ × Lean.Expr × Lean.Expr) := do
  let ⟨binders, type⟩ := type.decompose_forallE
  let deBruijn := (binders.zipParity parity .instImplicit).zipIdx.filterMap fun ⟨⟨bit, _⟩, deBruijn⟩ => if bit then some deBruijn else none
  for deBruijn in deBruijn do
    if type.containsBVar deBruijn then
      let ⟨_, instType, _⟩ := binders[deBruijn]!
      panic! s!"The value of the mp/mpr theorem must not contain the given TypeClass : {instType.getAppFn.constName!}."
  let decDeBruijnIndex := fun type => deBruijn.foldr (fun deBruijn type => type.decDeBruijnIndex 1 deBruijn) type
  let type := decDeBruijnIndex type
  let binders := deBruijn.foldr
    (fun deBruijn binders =>
      let ⟨lowerPart, higherPart⟩ := binders.splitAt deBruijn
      let lowerPart := lowerPart.map fun ⟨binderName, binderType, binderInfo⟩ => ⟨binderName, binderType.decDeBruijnIndex 1, binderInfo⟩
      lowerPart ++ higherPart.tail
    )
    binders
  let context := binders.map fun ⟨binderName, binderType, _⟩ => (binderName, binderType)
  try
    type.println context "original type"
  catch _ =>
    Lean.logInfo "original type (println failed)"
  let ⟨layers, type⟩ := type.decomposeEventually
  try
    type.println context "after Eventually peel"
  catch _ =>
    Lean.logInfo "after Eventually peel (println failed)"
  let ⟨us, lhs, rhs⟩ := type.decomposeIff
  let ⟨given, imply, mp⟩ := if reverse then (rhs, lhs.incDeBruijnIndex 1, `Iff.mpr) else (lhs, rhs.incDeBruijnIndex 1, `Iff.mp)
  try
    given.println context "hypothesis"
  catch _ =>
    Lean.logInfo "hypothesis (println failed)"
  let binders : List (Name × Lean.Expr × BinderInfo) := binders.zipIdx.map fun ⟨⟨binderName, binderType, binderInfo⟩, deBruijn⟩ =>
    (binderName, binderType, (if binderInfo == .default && given.containsBVar deBruijn then .implicit else binderInfo))
  let telescope := fun lam hint body => do
    try
      body.println context s!"prior {hint}"
    catch _ =>
      Lean.logInfo "println failed"
    let body := binders.foldl
      (fun body ⟨binderName, binderType, binderInfo⟩ =>
        lam binderName binderType body binderInfo
      )
      body
    try
      body.println [] s!"final {hint}"
    catch _ =>
      Lean.logInfo "println failed"
    return body
  -- Raw theorem application (or extracted mp under parity), before optional Iff.mp/mpr.
  let hThm ←
    if parity > 0 then
      let ⟨lamBinders, intro⟩ := value.decompose_lam []
      let ⟨us, mp, mpr⟩ := intro.decomposeIff
      let mp := if reverse then mpr else mp
      Lean.logInfo s!"us = {us}"
      Lean.logInfo s!"mp = {mp}"
      for deBruijn in deBruijn do
        if mp.containsBVar deBruijn then
          let ⟨_, instType, _⟩ := lamBinders[deBruijn]!
          throwError "The proof of the mp/mpr theorem must not contain the given TypeClass[#{deBruijn}] {instType.getAppFn.constName!}."
      pure (decDeBruijnIndex mp)
    else
      pure (value.mkApp ((List.range binders.length).map fun i => .bvar i).reverse)
  if !layers.isEmpty then
    if parity > 0 then
      panic! "mp'/mpr' Eventually peeling does not support parity > 0 yet"
    let givenCore := if reverse then rhs else lhs
    let implyCore := if reverse then lhs else rhs
    let impCore := Lean.Expr.forallE `h givenCore (implyCore.incDeBruijnIndex 1) .default
    let typeBody := layers.wrapEventually impCore
    let valueBody := layers.buildEventuallyMp hThm us lhs rhs reverse
    return (
      binders.countP (·.snd.snd == .default),
      ← (typeBody, valueBody).mapM (telescope Expr.forallE "type") (telescope .lam "value")
    )
  let value :=
    if parity > 0 then
      hThm
    else
      (Lean.Expr.const mp us).mkApp [lhs, rhs, hThm]
  let ⟨h_curr, h_next⟩ := if and then ⟨[given], []⟩ else given.decomposeAnd
  Lean.logInfo s!"and = {and}"
  let h_name := (List.range h_curr.length).map fun i => .str default ("h" ++ i.toSubscriptString)
  let pNameType := h_name.zip h_curr
  let ⟨h₀, h₀Type⟩ := pNameType.head!
  let pNameType := pNameType.tail
  let size := h_curr.length
  let deBruijn := (List.range size).drop 1
  let bvar := (deBruijn.reverse.zip (h_curr.zip h_next)).foldr
    (fun ⟨deBruijn, h_curr, h_next⟩ bvar =>
      (Lean.Expr.const `And.intro us).mkApp [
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
  return (
    binders.countP (·.snd.snd == .default),
    ← (.forallE h₀ h₀Type imply .default, .lam h₀ h₀Type value .default).mapM (telescope Expr.forallE "type") (telescope .lam "value")
  )


def Expr.mpr' (type value : Lean.Expr) (parity : ℕ := 0) (and : Bool := false) : CoreM (ℕ × Lean.Expr × Lean.Expr) := Expr.mp' type value parity true and


def Expr.comm.is' (type mp mpr : Lean.Expr) (parity : ℕ := 0) : CoreM (List (Bool × Lean.Expr) × Lean.Expr × Lean.Expr) := do
  let ⟨binders, type⟩ := type.decompose_forallE
  let args := ((List.range binders.length).map fun i => .bvar i).reverse
  let binders := binders.zipParity parity
  let mp := mp.mkApp args
  let mpr := mpr.mkApp args
  let ⟨us, lhs, rhs⟩ := type.decomposeIff
  let lhs := lhs.comm
  let rhs := rhs.comm
  let telescope := fun localBinders lam hint body => do
    let mut body := body
    let mut context := binders.map fun ⟨_, binderName, binderType, _⟩ => (binderName, binderType)
    body.println context s!"prior {hint}"
    for ⟨declName, type, deBruijn⟩ in localBinders do
        let type := type.incDeBruijnIndex (deBruijn + 1)
        let declName :=
          match declName with
          | .str pre name => Name.str pre (name ++ "'")
          | _ => declName
        body := body.incDeBruijnIndex 1
        body := body.setDeBruijnIndex (deBruijn + 1) 0
        context := ⟨declName, type⟩ :: context
        body := .letE declName type (.app type.comm.symm (.bvar deBruijn)) body false
        body.println context hint
    body := binders.foldl (fun body ⟨comm, binderName, binderType, binderInfo⟩ => lam binderName (if comm then binderType.comm else binderType) body binderInfo) body
    body.println [] s!"final {hint}"
    return body
  let valueBinders := binders.zipIdx.filterMap fun ⟨⟨comm, binderName, binderType, _⟩, deBruijn⟩ => if comm then some (binderName, binderType, deBruijn) else none
  let (type, value) ← ((Lean.Expr.const `Iff us).mkApp [lhs, rhs], (Lean.Expr.const `Iff.intro us).mkApp [lhs, rhs, mp, mpr]).mapM
    (telescope (valueBinders.filterMap fun args@⟨_, _, deBruijn⟩ => if type.containsBVar deBruijn then some args else none) Expr.forallE "type")
    (telescope valueBinders .lam "value")
  return (
    binders.filterMap fun ⟨comm, _, binderType, binderInfo⟩ => if binderInfo == .default then some ⟨comm, binderType⟩ else none,
    type, value
  )


def Expr.is.comm' (type mp mpr : Lean.Expr) (parity : ℕ := 0) : CoreM (List (Bool × Lean.Expr) × Lean.Expr × Lean.Expr) := do
  let ⟨parity, type, value⟩ ← Expr.comm.is' type mp mpr parity
  let ⟨_, type, value⟩ ← Expr.comm' type value 0
  return (parity, type, value)


def Expr.mt' (type value : Lean.Expr) (parity : ℕ := 0) : CoreM (ℕ × Lean.Expr × Lean.Expr) := do
  let ⟨binders, type⟩ := type.decompose_forallE
  let defaultCount := binders.countP (·.snd.snd == .default)
  let parity :=
    if parity = 0 then
      1 <<< (defaultCount - 1)
    else
      parity
  let index := defaultCount - 1 - parity.log2
  println! "index = {index}"
  let context := binders.map fun ⟨binderName, binderType, _⟩ => (binderName, binderType)
  type.println context "old type"
  let b := type
  println! s!"binders = {binders}"
  let h_bvar := Lean.Expr.bvar index
  let h :=
    let ⟨us, args, lemmaName⟩ := type.decomposeNot
    if lemmaName == default then
      h_bvar
    else
      type.mpr h_bvar us args lemmaName
  println! s!"h = {h}"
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
  println! s!"binders = {binders}"
  type.println context "new type"
  let telescope := fun lam hint body => do
    body.println context s!"prior {hint}"
    let body := binders.foldl
      (fun body ⟨binderName, binderType, binderInfo⟩ =>
        lam binderName binderType body binderInfo
      )
      body
    body.println [] s!"final {hint}"
    return body
  -- mt {a b : Prop} (h₁ : a → b) (h₂ : ¬b) : ¬a
  value.println context "value"
  a.println context "a"
  let value := ((Lean.Expr.const `mt []).mkApp [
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
  return (index, ← (type, mp value).mapM (telescope Expr.forallE "type") (telescope .lam "value"))


def List.is.mt' (list : List String) (parity : List Bool := []) : List String :=
  list.decomposeOf parity fun list _ =>
    let i := list.idxOf "is"
    let ⟨lhs, rhs⟩ := list.splitAt i
    let lhs := lhs.Not
    let rhs := rhs.tail.Not
    lhs ++ "is" :: rhs

def Expr.is.mt' (type value : Lean.Expr) : CoreM (Lean.Expr × Lean.Expr) := do
  let ⟨binders, type⟩ := type.decompose_forallE
  let ⟨us, lhs, rhs⟩ := type.decomposeIff
  let context := binders.map fun ⟨binderName, binderType, _⟩ => (binderName, binderType)
  type.println context "old type"
  let newType := (Lean.Expr.const `Iff us).mkApp [lhs.Not, rhs.Not]
  newType.println context "new type"
  let args := ((List.range binders.length).map fun i => .bvar i).reverse
  let h := value.mkApp args
  let newValue := (Lean.Expr.const `Iff.not us).mkApp [lhs, rhs, h]
  let telescope := fun lam hint body => do
    body.println context s!"prior {hint}"
    let body := binders.foldl
      (fun body ⟨binderName, binderType, binderInfo⟩ =>
        lam binderName binderType body binderInfo
      )
      body
    body.println [] s!"final {hint}"
    return body
  return (← (newType, newValue).mapM (telescope Expr.forallE "type") (telescope .lam "value"))


def Expr.disjunction' (type value : Lean.Expr) (parity : ℕ := 0) (left : Bool := true) : CoreM (ℕ × Lean.Expr × Lean.Expr) := do
  let ⟨binders, type⟩ := type.decompose_forallE
  let defaultCount := binders.countP (·.snd.snd == .default)
  let parity :=
    if parity = 0 then
      1 <<< (defaultCount - 1)
    else
      parity
  let index := defaultCount - 1 - parity.log2
  println! "index = {index}"
  let context := binders.map fun ⟨binderName, binderType, _⟩ => (binderName, binderType)
  let ⟨h, given, info⟩ := binders[index]!
  let ⟨inl, inr⟩ : Lean.Expr × Lean.Expr:=
    if let .app (.app (.const `Or _) a) b := given then
      ⟨a, b⟩
    else
      panic! "disjunction not found"
  let binders := binders.set index ⟨h, if left then inl else inr, info⟩
  type.println context "old type"
  println! s!"binders = {binders}"
  type.println context "new type"
  let telescope := fun lam hint body => do
    body.println context s!"prior {hint}"
    let body := binders.foldl
      (fun body ⟨binderName, binderType, binderInfo⟩ =>
        lam binderName binderType body binderInfo
      )
      body
    body.println [] s!"final {hint}"
    return body
  let h_bvar := Lean.Expr.bvar index
  let intro := if left then `Or.inl else `Or.inr
  let value : Lean.Expr :=
    if index > 0 then
      let bvar := ((List.range binders.length).map fun i => (Expr.bvar i))
      let ⟨take, drop⟩ := bvar.splitAt index
      let drop := drop.tail.map fun e => e.incDeBruijnIndex 1
      let ⟨binderName, type, binderInfo⟩ := binders[index]!
      Lean.Expr.lam binderName type (value.mkApp ((take ++ drop).reverse ++ [h_bvar])) binderInfo
    else
      let args := ((List.range binders.length).map fun i => (.bvar i))
      let args := args.set index ((Lean.Expr.const intro []).mkApp [inl.incDeBruijnIndex 1, inr.incDeBruijnIndex 1, h_bvar])
      value.mkApp args.reverse
  value.println context "value"
  return (index, ← (type, value).mapM (telescope Expr.forallE "type") (telescope .lam "value"))


def Expr.subst' (type value : Lean.Expr) (subst : Lean.Expr → Lean.Expr) (parity : ℕ) : CoreM (Lean.Expr × Lean.Expr) := do
  let ⟨binders, type⟩ := type.decompose_forallE
  let binders := binders.zipParity parity
  let binders := binders.map fun ⟨comm, binderName, binderType, binderInfo⟩ =>
    (binderName, if comm then subst binderType else binderType, binderInfo)
  let context := binders.map fun ⟨binderName, binderType, _⟩ => (binderName, binderType)
  type.println context "old type"
  println! s!"binders = {binders}"
  let type := subst type
  type.println context "new type"
  let telescope := fun lam hint body => do
    body.println context s!"prior {hint}"
    let body := binders.foldl
      (fun body ⟨binderName, binderType, binderInfo⟩ =>
        lam binderName binderType body binderInfo
      )
      body
    body.println [] s!"final {hint}"
    return body
  let value : Lean.Expr :=
    let args := ((List.range binders.length).map fun i => (.bvar i))
    value.mkApp args.reverse
  value.println context "value"
  (type, value).mapM (telescope Expr.forallE "type") (telescope .lam "value")


def Expr.cast' (type value : Lean.Expr) (parity : ℕ := 0) (comm : Bool := false) : CoreM (List (Bool × Lean.Expr) × Lean.Expr × Lean.Expr) := do
  let ⟨binders, type⟩ := type.decompose_forallE
  -- let context := binders.map fun ⟨binderName, binderType, _⟩ => (binderName, binderType)
  -- type.println context "old type"
  let value := value.mkApp ((List.range binders.length).map fun i => .bvar i).reverse
  let (type, cast) := type.decompose (Expr.cast.type (value := value) (comm := comm)) (Expr.cast.value (comm := comm))
  -- type.println context "new type"
  let binders := binders.zipParity parity
  let telescope := fun localBinders lam hint body => do
    let mut body := body
    let mut context := binders.map fun ⟨_, binderName, binderType, _⟩ => (binderName, binderType)
    -- body.println context s!"prior {hint}"
    for ⟨declName, type, deBruijn⟩ in localBinders do
        let type := type.incDeBruijnIndex (deBruijn + 1)
        let declName :=
          match declName with
          | .str pre name => Name.str pre (name ++ "'")
          | _ => declName
        body := body.incDeBruijnIndex 1
        body := body.setDeBruijnIndex (deBruijn + 1) 0
        context := ⟨declName, type⟩ :: context
        body := .letE declName type (.app type.comm.symm (.bvar deBruijn)) body false
        body.println context hint
    body := binders.foldl (fun body ⟨comm, binderName, binderType, binderInfo⟩ => lam binderName (if comm then binderType.comm else binderType) body binderInfo) body
    body.println [] s!"final {hint}"
    return body
  let valueBinders := binders.zipIdx.filterMap fun ⟨⟨comm, binderName, binderType, _⟩, deBruijn⟩ => if comm then some (binderName, binderType, deBruijn) else none
  let (type, value) ← (type, .app cast value).mapM
    (telescope (valueBinders.filterMap fun args@⟨_, _, deBruijn⟩ => if type.containsBVar deBruijn then some args else none) Expr.forallE "type")
    (telescope valueBinders .lam "proof")
  return (
    binders.filterMap fun ⟨comm, _, binderType, binderInfo⟩ => if binderInfo == .default then some ⟨comm, binderType⟩ else none,
    type, value
  )


def Expr.substNat' (type value : Lean.Expr) (lit : Nat := 1) : MetaM (Lean.Expr × Lean.Expr) := do
  forallTelescope type fun args body => do
    let some (_, _, oneExpr) := body.findOfNatLit lit |
      throwError "subst': no OfNat literal {lit} found in the theorem type"
    let oneType ← inferType oneExpr
    withLocalDecl `n BinderInfo.implicit oneType fun n => do
      let body' :=
        if lit == 1 && (body.findOfNatLitInConstArg lit `List.Vector.repeat).isSome then
          body.replaceOfNatLitInConstArg lit `List.Vector.repeat n
            |>.replaceOfNatLitAsHMulLefts lit n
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


