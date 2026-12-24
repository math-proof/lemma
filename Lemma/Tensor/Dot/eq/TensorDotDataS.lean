import Lemma.Tensor.Dot.eq.SumMul__0
import Lemma.Vector.Dot.eq.SumMul
import Instance.Data.Tensor.Defs.Part3
open Tensor Vector


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A B : Tensor α [n]) :
-- imply
  A ⬝ᵥ B = (A.data ⬝ᵥ B.data : Tensor α []) := by
-- proof
  rw [Dot.eq.SumMul__0]
  apply Eq.of.EqDataS
  apply Eq.of.All_EqGetS.fin
  intro i
  fin_cases i
  repeat erw [Get_0.eq.Head.fin]
  simp [HeadDataSum.eq.SumData]
  rw [DataMul.eq.MulDataS]
  simp only [List.Vector.head]
  apply SumMul.eq.Dot

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A B : NDArray α [n]) :
-- imply
  A ⬝ᵥ B = (A.data ⬝ᵥ B.data : NDArray α []) := by
-- proof
  rw [Dot.eq.SumMul__0.ndarray]
  apply congrArg NDArray.mk
  funext i
  fin_cases i
  have hgo_cast : ∀ (k l : ℕ) (h : k = l) (f : Fin k → α),
      NDArray.sum.go k f = NDArray.sum.go l (fun j : Fin l => f[Fin.cast h.symm j]) := by
    intro k l h f
    subst l
    rfl
  change ((A * B).sum 0).data ⟨0, by simp⟩ =
    (NDArray.sum.go (n * 1) (fun j : Fin (n * 1) => A.data j * B.data j) : α)
  rw [hgo_cast (n * 1) n (Nat.mul_one n)]
  apply congrArg (NDArray.sum.go n)
  funext a
  simp only [Fin.val_cast, List.drop_succ_cons, List.drop_zero, List.prod_nil,
    Nat.zero_div, Nat.zero_mul, Nat.mul_one, Nat.zero_mod, Nat.zero_add, Nat.add_zero]
  rfl


-- created on 2026-08-08
-- updated on 2026-12-24
