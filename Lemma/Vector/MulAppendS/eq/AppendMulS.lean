import Lemma.Vector.GetMul.eq.MulGetS
import Lemma.Vector.GetAppend.eq.Get.of.Lt
import Lemma.Vector.GetAppend.eq.Get_Sub.of.Lt_Add.Ge
open Vector


@[path]
private lemma main
  [Mul α]
-- given
  (a c : List.Vector α n)
  (b d : List.Vector α m) :
-- imply
  (a ++ b) * (c ++ d) = a * c ++ b * d := by
-- proof
  ext i
  if h_i : n > i then
    rw [GetMul.eq.MulGetS.fin]
    repeat rw [GetAppend.eq.Get.of.Lt.fin h_i]
    rw [GetMul.eq.MulGetS.fin]
  else
    rw [GetMul.eq.MulGetS.fin]
    repeat rw [GetAppend.eq.Get_Sub.of.Lt_Add.Ge.fin (by grind) (by grind)]
    rw [GetMul.eq.MulGetS.fin]

@[path]
private lemma Fun
  [Mul α]
-- given
  (a c : Fin n → α)
  (b d : Fin m → α) :
-- imply
  (a ++ b) * (c ++ d) = a * c ++ b * d := by
-- proof
  funext i
  change Fin.append a b i * Fin.append c d i =
    Fin.append (fun j : Fin n => a[j] * c ⟨j.val, j.isLt⟩)
      (fun j : Fin m => b[j] * d[j]) i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp


-- created on 2026-08-23
-- updated on 2026-12-07
