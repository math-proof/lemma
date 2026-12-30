module
public import Def.FunctionFinProd.FunctionFinProdAppendRotate_1Drop.Nat
public import Def.FunctionFinProd.FunctionFinProdAppend_Rotate_SubMin_Length_1.Nat
public import Lemma.List.ProdPermute.eq.MulProd_ProdAppend
public import Lemma.List.ProdPermute__Neg.eq.MulProd_ProdDrop
@[expose] public section


/-- Move axis `i` by signed offset `d` in row-major data. -/
def Function.permute {s : List Nat} {α : Type*} (v : Fin s.prod → α)
    (i : Fin s.length) (d : Int) : Fin (s.permute i d).prod → α :=
  match d with
  | .ofNat 0 => cast (by simp [List.EqPermute]) v
  | .ofNat (n + 1) =>
    cast (congrArg (fun m => Fin m → α) (List.ProdPermute.eq.MulProd_ProdAppend i (n + 1)).symm)
      ((v.splitAt i).map fun row => row.permuteHead (n + 2)).flatten
  | .negSucc n =>
    cast (congrArg (fun m => Fin m → α) (List.ProdPermute__Neg.eq.MulProd_ProdDrop i (n + 1)).symm)
      ((v.splitAt (i + 1)).permuteTail (n + 2)).flatten
