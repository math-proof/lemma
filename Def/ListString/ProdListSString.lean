module
@[expose] public section


/-- Split module tokens at the `"of"` segment into a prefix and the `of · givens` tail. -/
def List.splitAtOf (list : List String) : List String × List String :=
  list.splitAt (list.idxOf "of")

/-- Split off the conclusion, keeping an explicit separator on the premise side.
A compact path starts with a domain and a predicate with any connected infix operators. -/
def List.splitImplication (xs : List String) : List String × List String :=
  if xs.contains "of" then xs.splitAtOf else
    let rec width : List String → Nat
      | op :: _ :: rest =>
        match op with
        | "eq" | "is" | "as" | "ne" | "lt" | "le" | "gt" | "ge" | "in" | "ou" | "et" | "ae" =>
          2 + width rest
        | _ => 0
      | _ => 0
    xs.splitAt (2 + width (xs.drop 2))
