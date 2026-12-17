module
public import Def.Data.String.String
@[expose] public section


def String.escape_specials (s : String) : String :=
  -- extract the pattern from the string : ([a-zA-Z]+)_(.*)
  let ⟨head, tail⟩ := List.span (fun ch => ch.isAlpha || ch.isSubscriptDigit) s.toList
  if tail[0]? == some '_' then
    let tail := tail.drop 1
    let tail := String.ofList <| tail.flatMap fun c =>
      if c == '{' then ['\\', '{']
      else if c == '}' then ['\\', '}']
      else if c == '_' then ['\\', '_']
      else [c]
    let formatStr :=
      match head.length with
      | 0 => "%s\\_%s"
      | 1 => "{%s}_{%s}"
      | _ =>  "{%s}\\_%s"
    formatStr.printf [String.ofList head, tail]
  else s

partial def String.transformPrefix (s : String) : String :=
  match s.toList with
  | s₀ :: s₁ :: expr =>
    match s₀, s₁, expr with
    | 'E', 'q', s₂ :: expr
    | 'N', 'e', s₂ :: expr
    | 'O', 'r', s₂ :: expr =>
      String.ofList (s₀ :: s₁ :: s₂.transformExpr expr)
    | 'S', 'E', s₂@'q' :: s₃ :: expr
    | 'I', 'f', s₂@'f' :: s₃ :: expr
    | 'H', 'E', s₂@'q' :: s₃ :: expr
    | 'A', 'n', s₂@'d' :: s₃ :: expr =>
      String.ofList (s₀ :: s₁ :: s₂ :: s₃.transformExpr expr)
    | 'L', 't', _
    | 'L', 'e', _
    | 'G', 't', _
    | 'G', 'e', _ =>
      let s₀ := if s₀ == 'L' then 'G' else 'L'
      match expr with
      | s₂ :: expr =>
        String.ofList (s₀ :: s₁ :: s₂.transformExpr expr)
      | _ =>
        String.ofList [s₀, s₁]
    | 'N', 'o', 't' :: expr =>
      "Not" ++ (String.ofList expr).transformPrefix
    | 'A', 'l', 'l' :: '_' :: rest =>
      "All_" ++ (String.ofList rest).transformPrefix
    | _, _, _ =>
      s
  | _ =>
    s

def String.Not (s : String) : String :=
  if s.startsWith "Not" then
    (s.drop 3).toString
  else if s.startsWith "Eq" then
    "Ne" ++ (s.drop 2).toString
  else if s.startsWith "Ne" then
    "Eq" ++ (s.drop 2).toString
  else
    "Not" ++ s
