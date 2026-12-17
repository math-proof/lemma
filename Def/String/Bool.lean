module
@[expose] public section


def String.is_relational_operator : String → Bool
  | "et" | "ou" | "to" | "eq" | "ne" | "gt" | "lt" | "ge" | "le" | "in" | "as" | "dvd" | "subset" | "supset" => true
  | _ => false
