import Lemma.Fin.MulSum.eq.Sum_Mul
import Lemma.Finset.Mul_Sum.eq.Sum_Mul
import Lemma.Tensor.Dot.eq.Sum_MulGetS
import Lemma.Tensor.GetDotDot.eq.DotDotGet
import Lemma.Tensor.GetDot_Dot.eq.Dot_Dot_GetT
import Lemma.Tensor.EqGetT
import Lemma.Finset.Sum.of.All_Eq
open Tensor Fin Vector Finset
set_option maxHeartbeats 500000


@[path]
private lemma vmv
  [NonUnitalSemiring α]
-- given
  (v : Tensor α [m])
  (M : Tensor α [m, n])
  (w : Tensor α [n]) :
-- imply
  (v ⬝ᵥ M) ⬝ᵥ w = v ⬝ᵥ (M ⬝ᵥ w) := by
-- proof
  apply (Dot.eq.Sum_MulGetS (v ⬝ᵥ M) w).trans
  apply Eq.trans _ (Dot.eq.Sum_MulGetS v (M ⬝ᵥ w)).symm
  trans ∑ k : Fin n, id (α := Tensor α []) (v ⬝ᵥ (Mᵀ[k] : Tensor α [m])) * id (α := Tensor α []) w[k]
  ·
    apply Sum.of.All_Eq
    intro k _
    apply congrArg (fun t => id (α := Tensor α []) t * id (α := Tensor α []) w[k])
    apply (Tensor.Get.of.Eq.fin (Dot.eq.GetDotUnsqueeze_0 v M) k).trans
    apply (GetDot.eq.DotGetS (v.unsqueeze 0) M ⟨0, by simp⟩ k).trans
    apply congrArg (fun t : Tensor α [m] => t ⬝ᵥ (Mᵀ[k] : Tensor α [m]))
    apply EqGetUnsqueeze_0.nat
  trans ∑ k : Fin n, (∑ i : Fin m, id (α := Tensor α []) v[i] * id (α := Tensor α []) M[i][k]) * id (α := Tensor α []) w[k]
  ·
    apply Sum.of.All_Eq
    intro k _
    apply congrArg (fun t => t * id (α := Tensor α []) w[k])
    apply Eq.trans (Dot.eq.Sum_MulGetS v (Mᵀ[k] : Tensor α [m]))
    apply Sum.of.All_Eq
    intro i _
    apply congrArg (fun t => id (α := Tensor α []) v[i] * id (α := Tensor α []) t)
    apply EqGetT
  trans ∑ k : Fin n, ∑ i : Fin m, id (α := Tensor α []) v[i] * id (α := Tensor α []) M[i][k] * id (α := Tensor α []) w[k]
  ·
    apply Sum.of.All_Eq
    intro k _
    let f := fun i : Fin m => id (α := Tensor α []) v[i] * id (α := Tensor α []) M[i][k]
    let x := id (α := Tensor α []) w[k]
    change (∑ i : Fin m, f i) * x = ∑ i : Fin m, f i * x
    apply Eq.trans (Mul _ _)
    apply Eq.trans (MulSum.eq.Sum_Mul f)
    apply Sum.of.All_Eq
    intro i _
    apply (Mul _ _).symm
  trans ∑ i : Fin m, ∑ k : Fin n, id (α := Tensor α []) v[i] * id (α := Tensor α []) M[i][k] * id (α := Tensor α []) w[k]
  ·
    apply Finset.sum_comm
  trans ∑ i : Fin m, ∑ k : Fin n, id (α := Tensor α []) v[i] * (id (α := Tensor α []) M[i][k] * id (α := Tensor α []) w[k])
  ·
    apply Sum.of.All_Eq
    intro i _
    apply Sum.of.All_Eq
    intro k _
    let a := id (α := Tensor α []) v[i]
    let b := id (α := Tensor α []) M[i][k]
    let c := id (α := Tensor α []) w[k]
    change a * b * c = a * (b * c)
    repeat rw [@Tensor.Mul]
    apply Eq.trans Nat.MulMul.eq.Mul_Mul
    rfl
  trans ∑ i : Fin m, id (α := Tensor α []) v[i] * ∑ k : Fin n, id (α := Tensor α []) M[i][k] * id (α := Tensor α []) w[k]
  ·
    apply Sum.of.All_Eq
    intro i _
    apply Eq.symm
    let a := id (α := Tensor α []) v[i]
    let f := fun k : Fin n => id (α := Tensor α []) M[i][k] * id (α := Tensor α []) w[k]
    change a * ∑ k : Fin n, f k = ∑ k : Fin n, a * f k
    apply Eq.trans (Mul _ _)
    apply Eq.trans (Mul_Sum.eq.Sum_Mul (s := Finset.univ) f a)
    apply Sum.of.All_Eq
    intro k _
    apply (Mul _ _).symm
  apply Sum.of.All_Eq
  intro i _
  apply congrArg (fun t => id (α := Tensor α []) v[i] * id (α := Tensor α []) t)
  apply Eq.trans _ (GetDot.eq.DotGet.une M w i).symm
  apply Eq.symm
  apply Dot.eq.Sum_MulGetS

@[path]
private lemma ndarray_vmv
  [NonUnitalSemiring α]
-- given
  (v : NDArray α [m])
  (M : NDArray α [m, n])
  (w : NDArray α [n]) :
-- imply
  (v ⬝ᵥ M) ⬝ᵥ w = v ⬝ᵥ (M ⬝ᵥ w) := by
-- proof
  apply (Dot.eq.Sum_MulGetS.ndarray (v ⬝ᵥ M) w).trans
  apply Eq.trans _ (Dot.eq.Sum_MulGetS.ndarray v (M ⬝ᵥ w)).symm
  trans ∑ k : Fin n, id (α := NDArray α []) (v ⬝ᵥ (M.T[k] : NDArray α [m])) * id (α := NDArray α []) w[k]
  ·
    apply Sum.of.All_Eq
    intro k _
    apply congrArg (fun t => id (α := NDArray α []) t * id (α := NDArray α []) w[k])
    apply (Tensor.Get.of.Eq.ndarray (Dot.eq.GetDotUnsqueeze_0.ndarray v M) k).trans
    apply (GetDot.eq.DotGetS.ndarray (v.unsqueeze 0) M ⟨0, by simp⟩ k).trans
    apply congrArg (fun t : NDArray α [m] => t ⬝ᵥ (M.T[k] : NDArray α [m]))
    apply EqGetUnsqueeze_0.ndarray_nat
  trans ∑ k : Fin n, (∑ i : Fin m, id (α := NDArray α []) v[i] * id (α := NDArray α []) M[i][k]) * id (α := NDArray α []) w[k]
  ·
    apply Sum.of.All_Eq
    intro k _
    apply congrArg (fun t => t * id (α := NDArray α []) w[k])
    apply Eq.trans (Dot.eq.Sum_MulGetS.ndarray v (M.T[k] : NDArray α [m]))
    apply Sum.of.All_Eq
    intro i _
    apply congrArg (fun t => id (α := NDArray α []) v[i] * id (α := NDArray α []) t)
    apply EqGetT.ndarray
  trans ∑ k : Fin n, ∑ i : Fin m, id (α := NDArray α []) v[i] * id (α := NDArray α []) M[i][k] * id (α := NDArray α []) w[k]
  ·
    apply Sum.of.All_Eq
    intro k _
    let f := fun i : Fin m => id (α := NDArray α []) v[i] * id (α := NDArray α []) M[i][k]
    let x := id (α := NDArray α []) w[k]
    change (∑ i : Fin m, f i) * x = ∑ i : Fin m, f i * x
    apply Eq.trans (Mul.ndarray _ _)
    apply Eq.trans (MulSum.eq.Sum_Mul f)
    apply Sum.of.All_Eq
    intro i _
    apply (Mul.ndarray _ _).symm
  trans ∑ i : Fin m, ∑ k : Fin n, id (α := NDArray α []) v[i] * id (α := NDArray α []) M[i][k] * id (α := NDArray α []) w[k]
  ·
    apply Finset.sum_comm
  trans ∑ i : Fin m, ∑ k : Fin n, id (α := NDArray α []) v[i] * (id (α := NDArray α []) M[i][k] * id (α := NDArray α []) w[k])
  ·
    apply Sum.of.All_Eq
    intro i _
    apply Sum.of.All_Eq
    intro k _
    let a := id (α := NDArray α []) v[i]
    let b := id (α := NDArray α []) M[i][k]
    let c := id (α := NDArray α []) w[k]
    change a * b * c = a * (b * c)
    repeat rw [@Tensor.Mul.ndarray]
    apply Eq.trans Nat.MulMul.eq.Mul_Mul
    rfl
  trans ∑ i : Fin m, id (α := NDArray α []) v[i] * ∑ k : Fin n, id (α := NDArray α []) M[i][k] * id (α := NDArray α []) w[k]
  ·
    apply Sum.of.All_Eq
    intro i _
    apply Eq.symm
    let a := id (α := NDArray α []) v[i]
    let f := fun k : Fin n => id (α := NDArray α []) M[i][k] * id (α := NDArray α []) w[k]
    change a * ∑ k : Fin n, f k = ∑ k : Fin n, a * f k
    apply Eq.trans (Mul.ndarray _ _)
    apply Eq.trans (Mul_Sum.eq.Sum_Mul (s := Finset.univ) f a)
    apply Sum.of.All_Eq
    intro k _
    apply (Mul.ndarray _ _).symm
  apply Sum.of.All_Eq
  intro i _
  apply congrArg (fun t => id (α := NDArray α []) v[i] * id (α := NDArray α []) t)
  apply Eq.trans _ (GetDot.eq.DotGet.ndarray_une M w i).symm
  apply Eq.symm
  apply Dot.eq.Sum_MulGetS.ndarray

@[path]
private lemma vmm
  [NonUnitalSemiring α]
-- given
  (v : Tensor α [m])
  (M : Tensor α [m, n])
  (N : Tensor α [n, o]) :
-- imply
  (v ⬝ᵥ M) ⬝ᵥ N = v ⬝ᵥ (M ⬝ᵥ N) := by
-- proof
  apply Tensor.Eq.of.All_EqGetS.fin
  intro j
  apply (Tensor.Get.of.Eq.fin (Dot.eq.GetDotUnsqueeze_0 (v ⬝ᵥ M) N) j).trans
  apply (GetDot.eq.DotGetS ((v ⬝ᵥ M).unsqueeze 0) N ⟨0, by simp⟩ j).trans
  apply Eq.trans
  ·
    apply congrArg (fun t : Tensor α [n] => t ⬝ᵥ (Nᵀ[j] : Tensor α [n]))
    apply EqGetUnsqueeze_0.nat
  apply Eq.trans (vmv v M (Nᵀ[j] : Tensor α [n]))
  apply Eq.trans _ (Tensor.Get.of.Eq.fin (Dot.eq.GetDotUnsqueeze_0 v (M ⬝ᵥ N)) j).symm
  apply Eq.trans _ (GetDot_Dot.eq.Dot_Dot_GetT (v.unsqueeze 0) M N ⟨0, by simp⟩ j).symm
  apply congrArg (fun t : Tensor α [m] => t ⬝ᵥ (M ⬝ᵥ Nᵀ[j]))
  apply Eq.symm
  apply EqGetUnsqueeze_0

@[path]
private lemma ndarray_vmm
  [NonUnitalSemiring α]
-- given
  (v : NDArray α [m])
  (M : NDArray α [m, n])
  (N : NDArray α [n, o]) :
-- imply
  (v ⬝ᵥ M) ⬝ᵥ N = v ⬝ᵥ (M ⬝ᵥ N) := by
-- proof
  apply Tensor.Eq.of.All_EqGetS.ndarray
  intro j
  apply (Tensor.Get.of.Eq.ndarray (Dot.eq.GetDotUnsqueeze_0.ndarray (v ⬝ᵥ M) N) j).trans
  apply (GetDot.eq.DotGetS.ndarray ((v ⬝ᵥ M).unsqueeze 0) N ⟨0, by simp⟩ j).trans
  apply Eq.trans
  ·
    apply congrArg (fun t : NDArray α [n] => t ⬝ᵥ (N.T[j] : NDArray α [n]))
    apply EqGetUnsqueeze_0.ndarray_nat
  apply Eq.trans (ndarray_vmv v M (N.T[j] : NDArray α [n]))
  apply Eq.trans _ (Tensor.Get.of.Eq.ndarray (Dot.eq.GetDotUnsqueeze_0.ndarray v (M ⬝ᵥ N)) j).symm
  apply Eq.trans _ (GetDot_Dot.eq.Dot_Dot_GetT.ndarray (v.unsqueeze 0) M N ⟨0, by simp⟩ j).symm
  apply congrArg (fun t : NDArray α [m] => t ⬝ᵥ (M ⬝ᵥ N.T[j]))
  apply Eq.symm
  apply EqGetUnsqueeze_0.ndarray

@[path]
private lemma mmv
  [NonUnitalSemiring α]
-- given
  (M : Tensor α [l, m])
  (N : Tensor α [m, n])
  (v : Tensor α [n]) :
-- imply
  (M ⬝ᵥ N) ⬝ᵥ v = M ⬝ᵥ (N ⬝ᵥ v) := by
-- proof
  apply Tensor.Eq.of.All_EqGetS.fin
  intro i
  apply (GetDot.eq.DotGet.une (M ⬝ᵥ N) v i).trans
  apply Eq.trans _ (GetDot.eq.DotGet.une M (N ⬝ᵥ v) i).symm
  apply Eq.trans (congrArg (fun t : Tensor α [n] => t ⬝ᵥ v) (GetDot.eq.DotGet M N i))
  apply vmv

@[path]
private lemma ndarray_mmv
  [NonUnitalSemiring α]
-- given
  (M : NDArray α [l, m])
  (N : NDArray α [m, n])
  (v : NDArray α [n]) :
-- imply
  (M ⬝ᵥ N) ⬝ᵥ v = M ⬝ᵥ (N ⬝ᵥ v) := by
-- proof
  apply Tensor.Eq.of.All_EqGetS.ndarray
  intro i
  apply (GetDot.eq.DotGet.ndarray_une (M ⬝ᵥ N) v i).trans
  apply Eq.trans _ (GetDot.eq.DotGet.ndarray_une M (N ⬝ᵥ v) i).symm
  apply Eq.trans (congrArg (fun t : NDArray α [n] => t ⬝ᵥ v) (GetDot.eq.DotGet.ndarray M N i))
  apply ndarray_vmv

/--
tensor version of Matrix.mul_assoc
-/
@[path]
private lemma main
  [NonUnitalSemiring α]
-- given
  (L : Tensor α [l, m])
  (M : Tensor α [m, n])
  (N : Tensor α [n, o]) :
-- imply
  (L ⬝ᵥ M) ⬝ᵥ N = L ⬝ᵥ (M ⬝ᵥ N) := by
-- proof
  apply Tensor.Eq.of.All_EqGetS.fin
  intro i
  apply Tensor.Eq.of.All_EqGetS.fin
  intro j
  apply (GetDotDot.eq.DotDotGet L M N i j).trans
  apply Eq.trans _ (GetDot_Dot.eq.Dot_Dot_GetT L M N i j).symm
  apply vmv

@[path]
private lemma ndarray
  [NonUnitalSemiring α]
-- given
  (L : NDArray α [l, m])
  (M : NDArray α [m, n])
  (N : NDArray α [n, o]) :
-- imply
  (L ⬝ᵥ M) ⬝ᵥ N = L ⬝ᵥ (M ⬝ᵥ N) := by
-- proof
  apply Tensor.Eq.of.All_EqGetS.ndarray
  intro i
  apply Tensor.Eq.of.All_EqGetS.ndarray
  intro j
  apply (GetDotDot.eq.DotDotGet.ndarray L M N i j).trans
  apply Eq.trans _ (GetDot_Dot.eq.Dot_Dot_GetT.ndarray L M N i j).symm
  apply ndarray_vmv


-- created on 2025-05-03
-- updated on 2026-12-29
