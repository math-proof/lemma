import Lemma.Matrix.BandPart.of.Ge_Sub_1
import Lemma.Matrix.XEqMulSoftmaxAdd_MulSub_1Infty_Stack_DivVecMulGetS_SliceGetS
import Lemma.Vector.Sum_IteIn_Ico.eq.SumGetSlice
open Matrix Hyperreal Vector
open scoped Matrix
set_option maxHeartbeats 800000


/--
For a lower-triangular causal mask the banded softmax of `A` applied to `V` is infinitesimally
close to the ordinary softmax over the causal window `[0, i]` of each row:

\[
\left(\mathrm{softmax}(A + (\Xi - 1)\infty)\,V\right)_{ia}
\approx
\sum_{j \le i}
  \frac{e^{A_{ij}}}{\sum_{j' \le i} e^{A_{ij'}}}\,V_{ja}.
\]
-/
@[path]
private lemma main
  [NeZero (n : ℕ)]
  {d_z : ℕ}
-- given
  (A : ℝ ^ (n × n))
  (V : ℝ ^ (n × d_z)) :
-- imply
  let Ξ := (𝟙[n, n] : ℝ* ^ (n × n)).tril
  ∀ i a,
    (((Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + (Ξ - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * Matrix.of fun (p : Fin n) (q : Fin d_z) => (V p q : ℝ*)) i a ≈
      ↑(∑ j : Fin n,
        (if 0 ≥ (j : ℤ) - (i : ℤ) then Real.exp (A i j) else 0) / (∑ j' : Fin n, if 0 ≥ (j' : ℤ) - (i : ℤ) then Real.exp (A i j') else 0) * V[j] a) := by
-- proof
  intro Ξ i a
  have hband :
    (𝟙[n, n] : ℝ* ^ (n × n)).tril =
      (𝟙[n, n] : ℝ* ^ (n × n)).band_part (n - 1) 0 :=
    (BandPart.of.Ge_Sub_1 (Nat.le_refl (n - 1))).symm
  have hslice :=
    XEqMulSoftmaxAdd_MulSub_1Infty_Stack_DivVecMulGetS_SliceGetS
      (n := n) (d_z := d_z) (l := n - 1) (u := 0) A V
  have hLHS :
    (((Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + (Ξ - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * Matrix.of fun (p : Fin n) (q : Fin d_z) => (V p q : ℝ*)) =
      (((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (n - 1) 0 - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * (V : ℝ* ^ (n × d_z))) := by
    simp only [Ξ, hband]
  rw [hLHS]
  refine (hslice i a).trans (XEq.of.Eq ?_)
  unfold Matrix.of
  erw [Equiv.refl_apply, Equiv.refl_apply]
  have hβ : (i : ℕ) - (n - 1) = 0 := by
    have := i.isLt
    omega
  have hζ : n ⊓ ((i : ℕ) + 0 + 1) = (i : ℕ) + 1 := by
    have := i.isLt
    omega
  simp only [GetElem.fin]
  apply congrArg (fun x : ℝ => (x : ℝ*))
  unfold Function.softmax
  simp only [Matrix.vecMul, dotProduct, Function.sum, finsum_eq_sum_of_fintype, HDiv.hDiv]
  let β : ℕ := (i : ℕ) - (n - 1)
  let ζ : ℕ := min n ((i : ℕ) + 1)
  have hIco (j : Fin n) : (↑j ∈ Set.Ico β ζ) ↔ 0 ≥ (j : ℤ) - (i : ℤ) := by
    simp only [β, ζ, Set.mem_Ico, hβ, hζ]
    have := j.isLt
    omega
  have hnum :=
    Sum_IteIn_Ico.eq.SumGetSlice.fun
      (fun k : Fin n => Real.exp (A i k) * V[k] a) β ζ
  have hden :=
    Sum_IteIn_Ico.eq.SumGetSlice.fun
      (fun k : Fin n => Real.exp (A i k)) β ζ
  have hslice_num :
    (∑ x, Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) x * Function.getSliceFin (fun j => V[j]) ⟨↑β, ↑ζ, 1⟩ x a) =
      Function.sum (Function.getSliceFin (fun k : Fin n => Real.exp (A i k) * V[k] a) ⟨↑β, ↑ζ, 1⟩) := by
    simp only [Function.sum, finsum_eq_sum_of_fintype, Function.getSliceFin, Matrix.getElem_apply, Exp.exp]
  have hslice_den :
    (∑ x, Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) x) =
      Function.sum (Function.getSliceFin (fun k : Fin n => Real.exp (A i k)) ⟨↑β, ↑ζ, 1⟩) := by
    simp only [Function.sum, finsum_eq_sum_of_fintype, Function.getSliceFin, Matrix.getElem_apply, Exp.exp]
  have hLHS_sum :
    (∑ x, Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) x / (∑ y, Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) y) * Function.getSliceFin (fun j => V[j]) ⟨↑β, ↑ζ, 1⟩ x a) =
      (∑ k : Fin n, if ↑k ∈ Set.Ico β ζ then Real.exp (A i k) * V[k] a else 0) / ∑ k : Fin n, if ↑k ∈ Set.Ico β ζ then Real.exp (A i k) else 0 := by
    have hassoc :
      (∑ x, Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) x / (∑ y, Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) y) * Function.getSliceFin (fun j => V[j]) ⟨↑β, ↑ζ, 1⟩ x a) =
        (∑ x, Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) x * Function.getSliceFin (fun j => V[j]) ⟨↑β, ↑ζ, 1⟩ x a) / ∑ y, Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) y := by
      have hterm x :
        Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) x / (∑ y, Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) y) * Function.getSliceFin (fun j => V[j]) ⟨↑β, ↑ζ, 1⟩ x a =
          Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) x * Function.getSliceFin (fun j => V[j]) ⟨↑β, ↑ζ, 1⟩ x a / ∑ y, Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) y :=
        div_mul_eq_mul_div _ _ _
      simp_rw [hterm]
      apply Eq.symm
      apply Finset.sum_div
    rw [hassoc, hslice_num, hslice_den, ← hnum, ← hden]
    simp only [GetElem.getElem]
  have hRHS_sum :
    (∑ x : Fin n,
        (if 0 ≥ (x : ℤ) - (i : ℤ) then Real.exp (A i x) else 0) / (∑ j' : Fin n, if 0 ≥ (j' : ℤ) - (i : ℤ) then Real.exp (A i j') else 0) * V[x] a) =
      (∑ k : Fin n, if ↑k ∈ Set.Ico β ζ then Real.exp (A i k) * V[k] a else 0) / ∑ k : Fin n, if ↑k ∈ Set.Ico β ζ then Real.exp (A i k) else 0 := by
    have hite (k : Fin n) :
      (if 0 ≥ (k : ℤ) - (i : ℤ) then Real.exp (A i k) else 0) =
        if ↑k ∈ Set.Ico β ζ then Real.exp (A i k) else 0 := by
      if hk : 0 ≥ (k : ℤ) - (i : ℤ) then
        rw [ite_eq_left hk, ite_eq_left ((hIco k).mpr hk)]
      else
        rw [ite_eq_right hk, ite_eq_right (mt (hIco k).mp hk)]
    simp_rw [hite]
    have hterm (x : Fin n) :
      (if ↑x ∈ Set.Ico β ζ then Real.exp (A i x) else 0) / (∑ j' : Fin n, if ↑j' ∈ Set.Ico β ζ then Real.exp (A i j') else 0) * V[x] a =
        (if ↑x ∈ Set.Ico β ζ then Real.exp (A i x) * V[x] a else 0) / ∑ j' : Fin n, if ↑j' ∈ Set.Ico β ζ then Real.exp (A i j') else 0 := by
      rw [div_mul_eq_mul_div]
      split_ifs <;> simp
    simp_rw [hterm]
    apply Eq.symm
    apply Finset.sum_div
  change
    (∑ x, Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) x / (∑ y, Exp.exp (Function.getSliceFin A[i] ⟨↑β, ↑ζ, 1⟩) y) * Function.getSliceFin (fun j => V[j]) ⟨↑β, ↑ζ, 1⟩ x a) =
      ∑ x : Fin n,
        (if 0 ≥ (x : ℤ) - (i : ℤ) then Real.exp (A i x) else 0) / (∑ j' : Fin n, if 0 ≥ (j' : ℤ) - (i : ℤ) then Real.exp (A i j') else 0) * V[x] a
  rw [hLHS_sum, hRHS_sum]


-- created on 2026-11-29
-- updated on 2026-12-25
