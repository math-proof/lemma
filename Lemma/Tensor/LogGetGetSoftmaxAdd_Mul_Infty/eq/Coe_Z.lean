import Lemma.Tensor.ToTorchSoftmax.eq.SoftmaxToTorch.Lt_Length
import Lemma.Tensor.ToTorchGet.eq.GetToTorch
import Instance.Log.Tensor
import Lemma.Tensor.XEqToTorchS
import Lemma.Tensor.SoftmaxAdd_Mul_Infty.eq.Cast_Stack_Ite_Block
import Lemma.Hyperreal.XEqCoeLog.of.XEqCoe.Ne_0
import Lemma.Vector.GetLog.eq.LogGet
open Tensor Hyperreal
set_option maxHeartbeats 500000

private lemma ndarray_log_scalar
  {X : NDArray ℝ* []} {r : ℝ}
-- given
  (h_r : r ≠ 0)
  (h : X ≈ (((r : ℝ) : NDArray ℝ []) : NDArray ℝ* [])) :
-- imply
  Log.log X ≈ (((Real.log r : ℝ) : NDArray ℝ []) : NDArray ℝ* []) := by
-- proof
  have h' := (Tensor.XEq.is.XEqDataS.ndarray _ _).mp h
  apply (Tensor.XEq.is.XEqDataS.ndarray _ _).mpr
  intro i
  have hi : i.val = 0 := by have := i.2; simpa using this
  have i0 : i = ⟨0, by simp⟩ := Fin.ext hi
  subst i0
  exact XEqCoeLog.of.XEqCoe.Ne_0 h_r (h' ⟨0, by simp⟩)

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
  {a z : Fin n → Fin m → ℝ}
  {i : Fin n} {j : Fin m}
-- given
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, P i j)
  (h : ∀ i j, P i j → z i j = a i j - Real.log (∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k)))
  (h_P : P i j) :
-- imply
  let Ξ : NDArray ℝ* [n, m] := [i : n] [j : m] ((decide (P i j) : Bool).toNat)
  let A : NDArray ℝ* [n, m] := ([i : n] [j : m] (a i j : NDArray ℝ []) : NDArray ℝ [n, m])
  Log.log ((A + (Ξ - 1) * ∞).softmax[i][j] : NDArray ℝ* []) ≈ (((z i j : ℝ) : NDArray ℝ []) : NDArray ℝ* []) := by
-- proof
  intro Ξ A
  have h0 := SoftmaxAdd_Mul_Infty.eq.Cast_Stack_Ite_Block.ndarray_log (P := P) (a := a) (z := z) h_ne h
  have h1 := All_XEqGetS.of.XEq.ndarray h0 i
  have h2 := All_XEqGetS.of.XEq.ndarray h1 j
  have he := ndarray_entry (fun i j => if P i j then Real.exp (z i j) else 0) i j
  have h3 : ((A + (Ξ - 1) * ∞).softmax[i][j] : NDArray ℝ* []) ≈
    (((Real.exp (z i j) : ℝ) : NDArray ℝ []) : NDArray ℝ* []) := by
    have h2' : ((A + (Ξ - 1) * ∞).softmax[i][j] : NDArray ℝ* []) ≈
      (((if P i j then Real.exp (z i j) else 0 : ℝ) : NDArray ℝ []) : NDArray ℝ* []) :=
      h2.trans (XEq.of.Eq.ndarray he)
    simpa [h_P] using h2'
  have h4 := ndarray_log_scalar (Real.exp_ne_zero (z i j)) h3
  rwa [Real.log_exp] at h4

/--
Entry of the hyperreal masked softmax (log form): for \( z_{ij} = a_{ij} - \log \sum_{k : P_{ik}} e^{a_{ik}} \) and an unmasked entry \( P_{ij} \),
\[
\log \operatorname{softmax}(a + ([P] - 1)\infty)_{ij} \approx z_{ij}.
\]
-/
@[path]
private lemma main
  {n m : ℕ}
-- given
  (P : Fin n → Fin m → Prop)
  [∀ i j, Decidable (P i j)]
  (a z : Fin n → Fin m → ℝ)
  (h_ne : ∀ i : Fin n, ∃ j : Fin m, P i j)
  (h : ∀ i j, P i j → z i j = a i j - Real.log (∑ k ∈ Finset.univ.filter (fun k => P i k), Real.exp (a i k)))
  (i : Fin n)
  (j : Fin m)
  (h_P : P i j) :
-- imply
  let Ξ : NDArray ℝ* [n, m] := [i : n] [j : m] ((decide (P i j) : Bool).toNat)
  let A : NDArray ℝ* [n, m] := ([i : n] [j : m] (a i j : NDArray ℝ []) : NDArray ℝ [n, m])
  Log.log (((A + (Ξ - 1) * ∞).toTorch.softmax.get i).get j : Torch.Tensor ℝ* []) ≈ (((z i j : ℝ) : NDArray ℝ []) : NDArray ℝ* []).toTorch := by
-- proof
  intro Ξ A
  rw [← ToTorchSoftmax.eq.SoftmaxToTorch.Lt_Length (s := [n, m]) (d := [n, m].length - 1) (by simp)]
  erw [← ToTorchGet.eq.GetToTorch i, ← ToTorchGet.eq.GetToTorch j]
  exact XEqToTorchS (ndarray (a := a) (z := z) h_ne h h_P)


-- created on 2026-10-01
-- updated on 2027-01-02
