module
public import Def.FC.OeisA108081_count_words_in_x_is_a_shifted.Part3
@[expose] public section


namespace OeisA108081

open Nat in
public inductive Expand : Word → Word → Prop
  | left (p s : Word) (z : ℤ) :
      Expand (p ++ z :: s) (p ++ leftChild z :: z :: s)
  | right (p s : Word) (z : ℤ) :
      Expand (p ++ z :: s) (p ++ z :: rightChild z :: s)

end OeisA108081
