module
@[expose] public section


/-- Split module tokens at the `"of"` segment into a prefix and the `of · givens` tail. -/
def List.splitAtOf (list : List String) : List String × List String :=
  list.splitAt (list.idxOf "of")
