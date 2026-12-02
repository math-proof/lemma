module

public import Lean

@[expose] public section

/-- Replace the first module token containing substring `Iff` by substituting that substring with `replacement`. -/
def List.replaceIffToken (tokens : List String) (replacement : String) : Option (List String) :=
  let rec loop (acc : List String) : List String → Option (List String)
    | [] => none
    | t :: ts =>
      let parts := t.splitOn "Iff"
      if parts.length ≥ 2 then
        some (acc.reverse ++ (parts.head! ++ replacement ++ String.intercalate "Iff" parts.tail!) :: ts)
      else
        loop (t :: acc) ts
  loop [] tokens
