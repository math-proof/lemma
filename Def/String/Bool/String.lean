module
@[expose] public section


def String.endsWithNumberedWord (s : String) (word : String) : Bool :=
  -- match the regexp expression : \\w+_\\d+
  if s.startsWith (word ++ "_") then
    let rest := s.drop (word.length + 1)
    !rest.isEmpty && rest.all Char.isDigit
  else
    false
