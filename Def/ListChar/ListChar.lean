module
@[expose] public section


/--
Drop the plural `S` after removing an `SEq` prefix.
Matches `([A-Z][a-z]+)S(?![a-z])` — e.g. `PermuteS__Neg` → `Permute__Neg`, but `PermuteSign` unchanged.
-/
partial def List.dropSEqPluralS (cs : List Char) : List Char :=
  match cs with
  | [] => []
  | c :: cs' =>
    if c.isUpper then
      let lowers := cs'.takeWhile (·.isLower)
      if lowers.isEmpty then
        cs
      else
        let rest := cs'.drop lowers.length
        let dropPluralS :=
          match rest with
          | 'S' :: rest' =>
            match rest' with
            | [] => true
            | c' :: _ => !c'.isLower
          | _ => false
        if dropPluralS then
          c :: lowers ++ rest.drop 1
        else
          cs
    else
      cs
