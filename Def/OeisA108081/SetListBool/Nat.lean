module
public import Def.FC.OeisA108081_count_words_in_x_is_a_shifted.Part11
public import Def.OeisA108081.Prop.ListBool
@[expose] public section


namespace OeisA108081

def CenteredTreeBits (m : ℕ) : Set (List Bool) :=
  {b | b ∈ ForestBits m ∧ ∃ p s,
    false :: b ++ [false] = p ++ [false, false, false] ++ s ∧
    BitBalanced p ∧ BitBalanced s}

def PrefixBits (j : ℕ) : Set (List Bool) :=
  {p | p.length = 2 * j ∧ BitBalanced p ∧
    (p = [] ∨ p.head? = some false) ∧ CrossingFree p}

def SuffixBits (k : ℕ) : Set (List Bool) :=
  {s | s.length = 2 * k ∧ BitBalanced s ∧
    (s = [] ∨ s.getLast? = some false)}

def AllPrefixBits (j : ℕ) : Set (List Bool) :=
  {p | p.length = 2 * j ∧ BitBalanced p ∧
    (p = [] ∨ p.head? = some false)}

end OeisA108081
