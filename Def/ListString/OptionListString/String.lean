module

public import Lean
public import Def.ListString.ProdListSString

@[expose] public section

/-- Replace the first `Iff` in the conclusion, preserving the domain and premises. -/
def List.replaceIffToken (tokens : List String) (replacement : String) : Option (List String) :=
  let rec loop (acc : List String) : List String → Option (List String)
    | [] => none
    | t :: ts =>
      let parts := t.splitOn "Iff"
      if parts.length ≥ 2 then
        some (acc.reverse ++ (parts.head! ++ replacement ++ String.intercalate "Iff" parts.tail!) :: ts)
      else
        loop (t :: acc) ts
  let (first, rest) := tokens.splitImplication
  (loop [] first.tail).map fun result => first.take 1 ++ result ++ rest
