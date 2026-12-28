module
public import Def.String.Expr.Expr
@[expose] public section


/-- Print one defMove comparison row per local declaration. IDs are local to each row. -/
public partial def Lean.Environment.defMoveFingerprints (env : Environment) : IO Unit := do
  let mod := env.mainModule.toString
  for (name, info) in env.constants.map₂.toList do
    unless (`String.defPathFingerprintExpr).isPrefixOf name ||
        (`String.defPathNormalizeName).isPrefixOf name do
      let fp ← fingerprint mod info
      let row := Json.arr #[Json.str (mod.defPathNormalizeName name).toString, Json.str fp]
      IO.println ("DEF_PATH_OPEN " ++ row.compress)
where
  helper (n : Name) : Name :=
    let stripQuotes (s : String) : String :=
      if s.startsWith "«" && s.endsWith "»" then ((s.drop 1).dropEnd 1).copy else s
    let isDigitString (s : String) : Bool :=
      !s.isEmpty && s.all Char.isDigit
    let isMatchIndex (s : String) : Bool :=
      match s.splitOn "_" with
      | [] => false
      | parts => parts.all isDigitString
    let s := stripQuotes n.toString
    let rewriteSparse :=
      match s.splitOn "._sparseCasesOn_" with
      | [owner, idx] =>
        if !owner.isEmpty && isDigitString idx then some `_sparseCasesOn_N else none
      | _ => none
    match rewriteSparse with
    | some n' => n'
    | none =>
      match s.splitOn ".match_" with
      | parts =>
        if parts.length >= 2 then
          let idx := parts.getLast!
          let owner := ".".intercalate parts.dropLast
          if !owner.isEmpty && isMatchIndex idx then `match_N else n
        else n

  -- Encode name components separately so quoted strings cannot alias dotted names.
  frame (s : String) : String :=
    toString s.utf8ByteSize ++ ":" ++ s

  key : Name → String
    | .anonymous => ""
    | .num p i => key p ++ "#" ++ toString i
    | .str p s => key p ++ "." ++ frame s

  -- Postorder IDs depend only on normalized children, never on allocation or hash order.
  intern (nodes : IO.Ref (Std.HashMap String Nat × Array String))
      (tag : String) (fields : List String := []) : IO Nat := do
    let record := tag ++ " " ++ String.join (fields.map frame)
    if let some i := (← nodes.get).1[record]? then return i
    let i := (← nodes.get).2.size
    nodes.modify fun (ids, rows) => (ids.insert record i, rows.push record)
    return i

  levelId (nodes : IO.Ref (Std.HashMap String Nat × Array String))
      (memo : IO.Ref (Std.HashMap Level Nat)) (l : Level) : IO Nat := do
    if let some i := (← memo.get)[l]? then return i
    let child := fun x => toString <$> levelId nodes memo x
    let i ← match l with
      | .zero => intern nodes "0"
      | .succ a => intern nodes "+" [← child a]
      | .max a b => intern nodes "max" [← child a, ← child b]
      | .imax a b => intern nodes "imax" [← child a, ← child b]
      | .param n => intern nodes "param" [key n]
      | .mvar m => intern nodes "um" [key m.name]
    memo.modify (·.insert l i)
    return i

  exprId (mod : String) (nodes : IO.Ref (Std.HashMap String Nat × Array String))
      (levels : IO.Ref (Std.HashMap Level Nat)) (memo : IO.Ref (ExprStructMap Nat))
      (e : Expr) : IO Nat := do
    if let some i := (← memo.get)[ExprStructEq.mk e]? then return i
    let child := fun x => toString <$> exprId mod nodes levels memo x
    let level := fun x => toString <$> levelId nodes levels x
    let i ← match e with
      | .bvar j => intern nodes "b" [toString j]
      | .fvar f => intern nodes "f" [key f.name]
      | .mvar m => intern nodes "m" [key m.name]
      | .sort l => intern nodes "s" [← level l]
      | .const n ls => intern nodes "c" (key (helper (mod.defPathNormalizeName n)) :: (← ls.mapM level))
      | .app .. =>
        let (head, args) := mod.defPathAppArgs e
        intern nodes "a" ((← child head) :: (← args.toList.mapM child))
      | .lam _ t b bi => intern nodes "λ" [reprStr bi, ← child t, ← child b]
      | .forallE _ t b bi => intern nodes "∀" [reprStr bi, ← child t, ← child b]
      | .letE _ t v b nd => intern nodes "let" [toString nd, ← child t, ← child v, ← child b]
      | .lit (.strVal s) => intern nodes "str" [s]
      | .lit (.natVal n) => intern nodes "nat" [toString n]
      | .mdata d b => intern nodes "data" [reprStr d.entries, ← child b]
      | .proj n j b => intern nodes "proj" [key (helper n), toString j, ← child b]
    memo.modify (·.insert ⟨e⟩ i)
    return i

  fingerprint (mod : String) (info : ConstantInfo) : IO String := do
    let nodes ← IO.mkRef ({}, #[])
    let levels ← IO.mkRef {}
    let memo ← IO.mkRef {}
    let visit := exprId mod nodes levels memo
    let t ← visit info.type
    let v ← (info.value? (allowOpaque := true)).mapM visit
    let roots := (Json.arr #[toJson (info.levelParams.map key), toJson t, toJson v]).compress
    return roots ++ "\n" ++ String.intercalate "\n" (← nodes.get).2.toList
