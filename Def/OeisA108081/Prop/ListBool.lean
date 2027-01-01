module
@[expose] public section


namespace OeisA108081

def BitBalanced (b : List Bool) : Prop := 2 * b.count true = b.length

def CrossingFree (p : List Bool) : Prop :=
  ∀ q t, p = q ++ [false, false, false] ++ t → ¬ BitBalanced q

end OeisA108081
