import Lemma.Tensor.ToTorchSoftmax.eq.SoftmaxToTorch.Lt_Length
import Lemma.Tensor.ToTorchGet.eq.GetToTorch
import Lemma.Tensor.SoftmaxAdd_Mul_Infty.eq.Cast_Stack_Ite_Block
open Tensor
set_option maxHeartbeats 500000

private lemma ndarray_entry {n m : ℕ}
-- given
  (f : Fin n → Fin m → ℝ)
  (i : Fin n)
  (j : Fin m) :
-- imply
  (([i : n] [j : m] ((f i j : ℝ) : NDArray ℝ []) : NDArray ℝ [n, m]) : NDArray ℝ* [n, m])[i][j] =
    ((f i j : ℝ) : NDArray ℝ* []) := by
-- proof
  have h1 := GetMap.eq.MapGet.ndarray
    (X := ([i : n] [j : m] ((f i j : ℝ) : NDArray ℝ []) : NDArray ℝ [n, m]))
    Hyperreal.ofReal i
  have h2 := EqGetStack.ndarray (fun i : Fin n => [j : m] ((f i j : ℝ) : NDArray ℝ [])) i
  have h3 := GetMap.eq.MapGet.ndarray
    (X := ([j : m] ((f i j : ℝ) : NDArray ℝ []) : NDArray ℝ [m]))
    Hyperreal.ofReal j
  have h4 := EqGetStack.ndarray (fun j : Fin m => ((f i j : ℝ) : NDArray ℝ [])) j
  erw [h1, h2]
  erw [h3, h4]
  rfl

@[path]
private lemma ndarray
  {n m : ℕ}
  {P : Fin n → Fin m → Prop} [∀ i j, Decidable (P i j)]
  {a w : Fin n → Fin m → ℝ}
-- given
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, P i j)
  (h : ∀ i j, P i j → w i j = Real.exp (a i j) / ∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k))
  (i : Fin n)
  (j : Fin m) :
-- imply
  let Ξ : NDArray ℝ* [n, m] := [i : n] [j : m] ((decide (P i j) : Bool).toNat)
  let A : NDArray ℝ* [n, m] := ([i : n] [j : m] (a i j : NDArray ℝ []) : NDArray ℝ [n, m])
  ((A + (Ξ - 1) * ∞).softmax[i][j] : NDArray ℝ* []).item ≈ ((if P i j then w i j else 0 : ℝ) : ℝ*) := by
-- proof
  intro Ξ A
  have h0 := SoftmaxAdd_Mul_Infty.eq.Cast_Stack_Ite_Block.ndarray (P := P) (a := a) (w := w) h_ne h
  have h1 := All_XEqGetS.of.XEq.ndarray h0 i
  have h2 := All_XEqGetS.of.XEq.ndarray h1 j
  have he := ndarray_entry (fun i j => if P i j then w i j else 0) i j
  have this := h2.trans (XEq.of.Eq.ndarray he)
  exact (Tensor.XEq.is.XEqDataS.ndarray _ _).mp this ⟨0, by simp⟩

/--
Scalar entry of the hyperreal masked softmax: for logits \( a_{ij} \), a mask \( P \) leaving every row at least one unmasked entry and weights \( w_{ij} = e^{a_{ij}} / \sum_{k : P_{ik}} e^{a_{ik}} \) on the unmasked entries,
\[
\operatorname{softmax}(a + ([P] - 1)\infty)_{ij} \approx [P_{ij}]\, w_{ij}.
\]
-/
@[path]
private lemma main
  {n m : ℕ}
-- given
  (P : Fin n → Fin m → Prop)
  [∀ i j, Decidable (P i j)]
  (a w : Fin n → Fin m → ℝ)
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, P i j)
  (h : ∀ i j, P i j → w i j = Real.exp (a i j) / ∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k))
  (i : Fin n)
  (j : Fin m) :
-- imply
  let Ξ : NDArray ℝ* [n, m] := [i : n] [j : m] ((decide (P i j) : Bool).toNat)
  let A : NDArray ℝ* [n, m] := ([i : n] [j : m] (a i j : NDArray ℝ []) : NDArray ℝ [n, m])
  (((A + (Ξ - 1) * ∞).toTorch.softmax.get i).get j : Torch.Tensor ℝ* []).item ≈ ((if P i j then w i j else 0 : ℝ) : ℝ*) := by
-- proof
  intro Ξ A
  rw [← ToTorchSoftmax.eq.SoftmaxToTorch.Lt_Length (s := [n, m]) (d := [n, m].length - 1) (by simp)]
  erw [← ToTorchGet.eq.GetToTorch i, ← ToTorchGet.eq.GetToTorch j]
  exact ndarray (a := a) (w := w) h_ne h i j


-- created on 2026-10-01
-- updated on 2027-01-02
