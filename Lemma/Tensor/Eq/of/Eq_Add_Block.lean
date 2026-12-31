import Lemma.Tensor.DataAdd.eq.AddDataS
import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Tensor.DataSub.eq.SubDataS
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.ExpAdd_MulInfty.eq.Mul_Stack_Bool.rect
import Lemma.Vector.GetAdd.eq.AddGetS
import Lemma.Vector.GetMul.eq.MulGet
import Lemma.Vector.GetSub.eq.SubGetS
open Tensor Vector


/--
py: `Ξ = I + [[0, 1], [1, 0]]` (identity plus the off-diagonal block mask) gives
`exp(a + (Ξ - 1) * ∞) ≈ Ξ * exp(a)` (hyperreal masked exponential).
Here `Ξ i j = 1` if `i = j ∨ ¬(i < h ↔ j < h)`, else `0`.
-/
@[path]
private lemma main
  {n h : ℕ}
  {Ξ : Tensor ℝ* [n, n]}
-- given
  (h_Ξ : Ξ = [i < n] [j < n] ((decide (i = j ∨ ¬(i.val < h ↔ j.val < h)) : Bool).toNat))
  (a : Tensor ℝ [n, n]) :
-- imply
  let a : Tensor ℝ* [n, n] := a
  Exp.exp (a + (Ξ - 1) * ∞) ≈ Ξ * Exp.exp a := by
-- proof
  intro a'
  have hbridge : a' + (Ξ - 1) * ∞ = a' - (1 - Ξ) * ∞ := by
    apply Eq.of.EqDataS
    simp only [DataSub.eq.SubDataS, DataAdd.eq.AddDataS, DataMul.eq.MulData]
    ext i
    simp only [Vector.GetSub.eq.SubGetS.fin, Vector.GetAdd.eq.AddGetS.fin, Vector.GetMul.eq.MulGet.fin]
    ring
  rw [_root_.mul_comm, hbridge]
  subst h_Ξ
  apply ExpAdd_MulInfty.eq.Mul_Stack_Bool.rect (fun (i : Fin n) (j : Fin n) => decide (i = j ∨ ¬(i.val < h ↔ j.val < h))) a

@[path]
private lemma ndarray
  {n h : ℕ}
  {Ξ : NDArray ℝ* [n, n]}
-- given
  (h_Ξ : Ξ = [i : n] [j : n] ((decide (i = j ∨ ¬(i.val < h ↔ j.val < h)) : Bool).toNat))
  (a : NDArray ℝ [n, n]) :
-- imply
  let a : NDArray ℝ* [n, n] := a
  Exp.exp (a + (Ξ - 1) * ∞) ≈ Ξ * Exp.exp a := by
-- proof
  intro a'
  have hbridge : a' + (Ξ - 1) * ∞ = a' - (1 - Ξ) * ∞ := by
    apply congrArg NDArray.mk
    funext i
    show a'.data i + (Ξ.data i - (1 : NDArray ℝ* [n, n]).data i) * ∞ =
      a'.data i - ((1 : NDArray ℝ* [n, n]).data i - Ξ.data i) * ∞
    have h1 : (1 : NDArray ℝ* [n, n]).data i = (1 : ℝ*) := rfl
    rw [h1]
    ring
  rw [_root_.mul_comm, hbridge]
  subst h_Ξ
  apply ExpAdd_MulInfty.eq.Mul_Stack_Bool.rect.ndarray (fun (i : Fin n) (j : Fin n) => decide (i = j ∨ ¬(i.val < h ↔ j.val < h))) a


-- created on 2026-09-27
-- updated on 2027-01-01
