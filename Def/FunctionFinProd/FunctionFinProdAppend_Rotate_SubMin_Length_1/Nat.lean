module
public import Def.FunctionFinProd.FunctionFinProdRotate.Nat
@[expose] public section


/-- Rotate the last `n` axes one place right within each row-major block. -/
def Function.permuteTail {s : List Nat} {α : Type*} (v : Fin s.prod → α) (n : Nat) :
    Fin (s.take (s.length - n) ++ (s.drop (s.length - n)).rotate (n ⊓ s.length - 1)).prod → α :=
  let rows := v.splitAt (s.length - n)
  cast (by simp only [List.prod_append]) (rows.map fun row => row.rotate (n ⊓ s.length - 1)).flatten
