module
public import Def.Char.Bool
@[expose] public section


def Char.transformExpr (s₀ : Char) (s : List Char) : List Char :=
  if s₀ == '_' then
    s
  else
    -- Only an S immediately following the first head token marks it as plural (/^[A-Z][a-z'₀-₉]*S/).
    let rest := s.dropWhile fun c => c.isLower || c == '\'' || c.isSubscriptDigit
    if s₀.isUpper && rest.head? == some 'S' then s₀ :: s else '_' :: s₀ :: s
