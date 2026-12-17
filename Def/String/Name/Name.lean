module
public import Lean
@[expose] public section

def String.defPathNormalizeName (moduleName : String) (n : Lean.Name) : Lean.Name :=
  let s := n.toString
  let pfx := "_private." ++ moduleName ++ "."
  if s.startsWith pfx then
    let rest := (s.drop pfx.length).toString
    let rest :=
      match rest.splitOn "." with
      | c :: rest' => if !c.isEmpty && c.all Char.isDigit then ".".intercalate rest' else rest
      | [] => rest
    Lean.Name.mkSimple ("_private.MODULE." ++ rest)
  else n
