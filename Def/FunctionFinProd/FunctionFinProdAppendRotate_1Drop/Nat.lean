module
public import Def.FunctionFinProd.FunctionFinProdRotate.Nat
@[expose] public section


/-- Rotate the first `n` axes one place left, keeping each trailing block intact. -/
def Function.permuteHead {s : List Nat} {α : Type*} (v : Fin s.prod → α) (n : Nat) :
    Fin ((s.take n).rotate 1 ++ s.drop n).prod → α :=
  cast (by simp only [List.prod_append]) ((v.splitAt n).rotate 1).flatten
