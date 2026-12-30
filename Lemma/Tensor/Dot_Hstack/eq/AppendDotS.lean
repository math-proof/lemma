import Lemma.Tensor.Dot.eq.Stack_Sum_MulGetS
import Lemma.Tensor.GetHstack.eq.Get.of.Lt
import Lemma.Tensor.GetHstack.eq.Get_Sub.of.GtAdd.Ge
import Lemma.Tensor.Stack.eq.AppendStackS
open Tensor


/--
Vector–matrix product distributes over column-block hstack.
-/
@[path]
private lemma main
  [Mul α] [AddCommMonoid α]
-- given
  (x : Tensor α [k])
  (X : Tensor α [k, p])
  (Y : Tensor α [k, q]) :
-- imply
  x ⬝ᵥ (X.hstack Y) = Tensor.vstack (id (α := Tensor α [p]) (x ⬝ᵥ X)) (id (α := Tensor α [q]) (x ⬝ᵥ Y)) := by
-- proof
  change id (α := Tensor α [p + q]) (x ⬝ᵥ (X.hstack Y)) = Tensor.vstack (id (α := Tensor α [p]) (x ⬝ᵥ X)) (id (α := Tensor α [q]) (x ⬝ᵥ Y))
  simp only [id]
  rw [Dot.eq.Stack_Sum_MulGetS.vm x (X.hstack Y), Dot.eq.Stack_Sum_MulGetS.vm x X, Dot.eq.Stack_Sum_MulGetS.vm x Y]
  let f (j : ℕ) : Tensor α [] :=
    if h : j < p + q then
      ∑ r : Fin k, id (α := Tensor α []) x[r] * id (α := Tensor α []) (id (α := Tensor α [p + q]) (X.hstack Y)[r])[j]
    else
      0
  calc
    _ = [j < p + q] f j := by
      apply Eq.of.All_EqGetS.fin
      intro j
      rw [EqGetStack.fin (fun j : Fin (p + q) => ∑ r : Fin k, id (α := Tensor α []) x[r] * id (α := Tensor α []) (X.hstack Y)[r][j]) j]
      rw [EqGetStack.fin (fun j : Fin (p + q) => f j) j]
      simp [f, j.isLt, GetElem.getElem, id]
    _ = Tensor.vstack ([j < p] f j) ([j < q] f (p + j)) :=
      Stack.eq.AppendStackS (n := p) (j := q) f
    _ = Tensor.vstack ([j < p] ∑ r : Fin k, id (α := Tensor α []) x[r] * id (α := Tensor α []) X[r][j]) ([j < q] ∑ r : Fin k, id (α := Tensor α []) x[r] * id (α := Tensor α []) Y[r][j]) := by
      apply congrArg₂ Tensor.vstack
      ·
        apply Eq.of.All_EqGetS.fin
        intro j
        rw [EqGetStack.fin (fun j : Fin p => f j) j]
        rw [EqGetStack.fin (fun j : Fin p => ∑ r : Fin k, id (α := Tensor α []) x[r] * id (α := Tensor α []) X[r][j]) j]
        simp only [f]
        rw [dite_eq_left (Nat.lt_add_right q j.isLt)]
        apply Finset.sum_congr rfl
        intro r _
        apply congrArg (HMul.hMul _)
        simpa [GetElem.getElem, id] using GetHstack.eq.Get.of.Lt j.isLt X Y r
      ·
        apply Eq.of.All_EqGetS.fin
        intro j
        rw [EqGetStack.fin (fun j : Fin q => f (p + j)) j]
        rw [EqGetStack.fin (fun j : Fin q => ∑ r : Fin k, id (α := Tensor α []) x[r] * id (α := Tensor α []) Y[r][j]) j]
        simp only [f]
        rw [dite_eq_left (Nat.add_lt_add_left j.isLt p)]
        apply Finset.sum_congr rfl
        intro r _
        apply congrArg (HMul.hMul _)
        simpa [GetElem.getElem, id] using
          GetHstack.eq.Get_Sub.of.GtAdd.Ge
            (j := p + (j : ℕ))
            (h₀ := Nat.le_add_right p j)
            (h₁ := Nat.add_lt_add_left j.isLt p) X Y r

@[path]
private lemma ndarray
  [Mul α] [AddCommMonoid α]
-- given
  (x : NDArray α [k])
  (X : NDArray α [k, p])
  (Y : NDArray α [k, q]) :
-- imply
  x ⬝ᵥ (X.hstack Y) = NDArray.vstack (id (α := NDArray α [p]) (x ⬝ᵥ X)) (id (α := NDArray α [q]) (x ⬝ᵥ Y)) := by
-- proof
  change id (α := NDArray α [p + q]) (x ⬝ᵥ (X.hstack Y)) = NDArray.vstack (id (α := NDArray α [p]) (x ⬝ᵥ X)) (id (α := NDArray α [q]) (x ⬝ᵥ Y))
  simp only [id]
  rw [Dot.eq.Stack_Sum_MulGetS.ndarray_vm x (X.hstack Y), Dot.eq.Stack_Sum_MulGetS.ndarray_vm x X, Dot.eq.Stack_Sum_MulGetS.ndarray_vm x Y]
  let f (j : ℕ) : NDArray α [] :=
    if h : j < p + q then
      ∑ r : Fin k, id (α := NDArray α []) x[r] * id (α := NDArray α []) (id (α := NDArray α [p + q]) (X.hstack Y)[r])[j]
    else
      0
  calc
    _ = [j : p + q] f j := by
      apply Eq.of.All_EqGetS.ndarray
      intro j
      erw [EqGetStack.ndarray (fun j : Fin (p + q) => ∑ r : Fin k, id (α := NDArray α []) x[r] * id (α := NDArray α []) (X.hstack Y)[r][j]) j]
      rw [EqGetStack.ndarray_fun f j]
      simp [f, j.isLt, GetElem.getElem, id]
    _ = NDArray.vstack ([j : p] f j) ([j : q] f (p + j)) :=
      Stack.eq.AppendStackS.ndarray (n := p) (j := q) f
    _ = NDArray.vstack ([j : p] ∑ r : Fin k, id (α := NDArray α []) x[r] * id (α := NDArray α []) X[r][j]) ([j : q] ∑ r : Fin k, id (α := NDArray α []) x[r] * id (α := NDArray α []) Y[r][j]) := by
      apply congrArg₂ NDArray.vstack
      ·
        apply Eq.of.All_EqGetS.ndarray
        intro j
        rw [EqGetStack.ndarray_fun f j]
        erw [EqGetStack.ndarray (fun j : Fin p => ∑ r : Fin k, id (α := NDArray α []) x[r] * id (α := NDArray α []) X[r][j]) j]
        simp only [f]
        rw [dite_eq_left (Nat.lt_add_right q j.isLt)]
        apply Finset.sum_congr rfl
        intro r _
        apply congrArg (HMul.hMul _)
        simpa [GetElem.getElem, id] using GetHstack.eq.Get.of.Lt.ndarray j.isLt X Y r
      ·
        apply Eq.of.All_EqGetS.ndarray
        intro j
        rw [EqGetStack.ndarray_fun (fun j : ℕ => f (p + j)) j]
        erw [EqGetStack.ndarray (fun j : Fin q => ∑ r : Fin k, id (α := NDArray α []) x[r] * id (α := NDArray α []) Y[r][j]) j]
        simp only [f]
        rw [dite_eq_left (Nat.add_lt_add_left j.isLt p)]
        apply Finset.sum_congr rfl
        intro r _
        apply congrArg (HMul.hMul _)
        simpa [GetElem.getElem, id] using
          GetHstack.eq.Get_Sub.of.GtAdd.Ge.ndarray
            (j := p + (j : ℕ))
            (h₀ := Nat.le_add_right p j)
            (h₁ := Nat.add_lt_add_left j.isLt p) X Y r


-- created on 2026-09-02
-- updated on 2026-12-29

