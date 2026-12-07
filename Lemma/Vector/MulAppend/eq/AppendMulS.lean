import Lemma.Vector.GetMul.eq.MulGet
import Lemma.Vector.GetAppend.eq.Get.of.Lt
import Lemma.Vector.GetAppend.eq.Get_Sub.of.Lt_Add.Ge
open Vector


@[path]
private lemma main
  [Mul α]
-- given
  (a : List.Vector α n)
  (b : List.Vector α m)
  (c : α) :
-- imply
  (a ++ b) * c = a * c ++ b * c := by
-- proof
  ext i
  if h_i : n > i then
    rw [GetMul.eq.MulGet.fin]
    repeat rw [GetAppend.eq.Get.of.Lt.fin h_i]
    rw [GetMul.eq.MulGet.fin]
  else
    rw [GetMul.eq.MulGet.fin]
    repeat rw [GetAppend.eq.Get_Sub.of.Lt_Add.Ge.fin (by grind) (by grind)]
    rw [GetMul.eq.MulGet.fin]

@[path]
private lemma Fun
  [Mul α]
-- given
  (a : Fin n → α)
  (b : Fin m → α)
  (c : α) :
-- imply
  (a ++ b) * c = a * c ++ b * c := by
-- proof
  funext i
  change Fin.append a b i * c = Fin.append (fun j => a[j] * c) (fun j => b[j] * c) i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp


-- created on 2026-08-23
-- updated on 2026-12-07
