import Instance.Div.Tensor
import Instance.HDiv.Tensor.Tensor.Tensor
import Def.Tensor.Tensor.DvdProdS.ListNat
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetRepeat.eq.Get_Mod
import Lemma.Nat.EqMod_1'0
open Vector Nat Int List


/--
attribute generated:
- [path](?lemma=Tensor.Div.eq.Div_Reshape)
- [comm](?lemma=Tensor.Div_Reshape.eq.Div)
-/
@[path, comm]
private lemma main
  [Div α]
-- given
  (X : Tensor α s)
  (A : Tensor α []) :
-- imply
  X / A = X / A.reshape s (by simp) := by
-- proof
  simp [HDiv.hDiv]
  simp [Div.div]
  simp [HDiv.hDiv]
  simp [Div.div]
  let ⟨X⟩ := X
  simp
  simp [Tensor.reshape]
  let ⟨A⟩ := A
  simp
  ext i
  simp
  rw [GetCast.eq.Get.of.Eq.fin]
  ·
    erw [GetRepeat.eq.Get_Mod.fin]
    simp [EqMod_1'0]
    simp [HDiv.hDiv]
    rfl
  ·
    rw [EqMulDiv.of.Dvd]
    simp

@[path, comm]
private lemma ndarray
  [Div α]
-- given
  (X : NDArray α s)
  (A : NDArray α []) :
-- imply
  X / A = X / A.reshape s (by simp) := by
-- proof
  apply congrArg NDArray.mk
  funext i
  simp only [HDiv.hDiv, NDArray.reshape]
  have h0 : ¬ ([].prod = 0) := by simp
  rw [dite_eq_right h0]
  apply congrArg (Div.div (X.data i))
  apply congrArg A.data
  apply Fin.ext
  simp [Nat.mod_one]


-- created on 2025-09-24
-- updated on 2026-12-28
