import Lemma.Tensor.Sum_0.eq.Sum_Get
import Instance.Coe.Function_Matrix_Fin.Tensor
import Lemma.Matrix.XEq_Vstack_MulSoftmaxMul_T_VstackGetS.All_XEq_MulSoftmax_Get_Slice
import Lemma.Hyperreal.XEqMulS.of.XEq.Imp_XEqInvS
import Lemma.Hyperreal.XEqSumS.of.All_XEq.OrAll_NotInfinite
import Instance.Coe.Tensor.Function_Matrix_Fin
open Matrix Hyperreal Tensor
open scoped Matrix
set_option maxHeartbeats 800000


local instance {α : Type*} {h m d : ℕ} :
  CoeOut (Torch.Tensor α ([h, m, d].eraseIdx 0)) (Torch.Tensor α [m, d]) where
  coe X := X

private lemma sum_heads
  [AddCommMonoid α]
  {h m d : ℕ}
-- given
  (A : Fin h → α ^ (m × d)) :
-- imply
  ((A : α ^ (h × m × d)).sum 0 : α ^ (m × d)) = ∑ i : Fin h, A[i] := by
-- proof
  ext j k
  let X : α ^ (h × m × d) := A
  let u := [m, d].equivFin (j, k, PUnit.unit)
  let e : NDArray α [m, d] →+ α := {
    toFun := fun Y => Y.data u
    map_zero' := rfl
    map_add' := fun _ _ => rfl
  }
  change e (X.toNDArray.sum 0) = _
  erw [Sum_0.eq.Sum_Get.ndarray, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (X.toNDArray.get i).data u = X.data (i, j, k, PUnit.unit)
  simp only [NDArray.get, NDArray.toVector, Torch.Tensor.toNDArray]
  apply congrArg X.data
  apply [h, m, d].equivFin.injective
  erw [Equiv.apply_symm_apply]
  apply Fin.ext
  change _ = u.val + [m, d].prod * i.val
  simp [Nat.mul_comm, Nat.add_comm]

private lemma representative
  {n p : ℕ}
-- given
  (Q K V : ℝ ^ (n × p)) :
-- imply
  ∃ H : ℝ ^ (n × p), (H : ℝ* ^ (n × p)) ≈
    ((Q : ℝ* ^ (n × p)) * (K : ℝ* ^ (n × p))ᵀ + ((𝟙[n, n] : ℝ* ^ (n × n)).tril - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * (V : ℝ* ^ (n × p)) := by
-- proof
  have mask (A : ℝ* ^ (n × n)) : A.triu (-(n : ℤ)) = A := by
    ext i j
    simp [Matrix.triu, Matrix.masked_fill]
    omega
  have score : (Q : ℝ* ^ (n × p)) * (K : ℝ* ^ (n × p))ᵀ = ↑(Q * Kᵀ) := by
    ext i j
    change (∑ a, (Q i a : ℝ*) * (K j a : ℝ*)) = Hyperreal.coeRingHom (∑ a, Q i a * K j a)
    rw [map_sum]
    rfl
  rw [score]
  have hv := XEq_Stack_VecMulSoftmaxVecMul_T_Get_Slice_Add_1 (l := n) Q K V
  rw [mask] at hv
  exact ⟨_, fun i j => (hv i j).symm⟩

private lemma project
  {h p d m : ℕ}
  {A : Fin h → ℝ* ^ (m × p)}
  {t : Fin m}
  {B : Fin h → Fin p → ℝ}
-- given
  (W : Fin h → ℝ ^ (p × d)) (a : Fin d)
  (h₀ : ∀ (i : Fin h) (j : Fin p), A[i][t][j] ≈ (B[i][j] : ℝ*)) :
-- imply
  (∑ i : Fin h, A[i] * (W[i] : ℝ* ^ (p × d))) t a ≈
    ↑(∑ i : Fin h, ∑ j : Fin p, B[i][j] * W[i][j][a]) := by
-- proof
  rw [Matrix.sum_apply]
  have lift_sum {k : ℕ} (f : Fin k → ℝ*) (g : Fin k → ℝ)
    (he : ∀ i, f i ≈ (g i : ℝ*)) : (∑ i, f i) ≈ ↑(∑ i, g i) := by
    refine (XEqSumS.of.All_XEq.OrAll_NotInfinite (Or.inl fun i => NotInfinite (g i)) he).trans (XEq.of.Eq ?_)
    exact (map_sum Hyperreal.coeRingHom.toRingHom g Finset.univ).symm
  refine lift_sum _ _ fun i => ?_
  rw [Matrix.mul_apply]
  refine lift_sum _ _ fun j => ?_
  exact XEqMulS.of.XEq.Imp_XEqInvS (h₀ i j) (fun he => absurd he (NotInfinite (W i j a)))

/--
Full-context causal multi-head attention (MHA) with a KV cache.
Each head appends the new key and value and reads the updated cache with
the new query. Each head projects its read before summing along axis 0. This adds one new row.
Earlier output rows are preserved up to infinitesimal error. The query
already includes the attention scale.
-/
@[path]
private lemma main
  {n h p d : ℕ}
  {Z : (n : ℕ) → ℝ ^ (n × d)}
  {Q K V : Fin h → ℕ → Fin p → ℝ}
  {«W^o» : ℝ ^ (h × p × d)}
-- given
  (h₀ : ∀ n, (Z n : ℝ* ^ (n × d)) ≈
    ((fun i : Fin h => (((Q[i][:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p)) * ((K[i][:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p))ᵀ + ((𝟙[n, n] : ℝ* ^ (n × n)).tril - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * ((V[i][:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p)) * ((«W^o» : Fin h → ℝ ^ (p × d))[i] : ℝ* ^ (p × d)) : ℝ* ^ (h × n × d)).sum 0 : ℝ* ^ (n × d))) :
-- imply
  (Z (n + 1) : ℝ* ^ (n + 1 × d)) ≈
    (Z n : ℝ* ^ (n × d)).vstack
      ((fun i : Fin h => ((Q[i][n] : ℝ* ^ (1 × p)) * (Matrix.vstack
        ((K[i][:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p))
        (K[i][n] : ℝ* ^ (1 × p)))ᵀ).softmax * Matrix.vstack
        ((V[i][:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p))
        (V[i][n] : ℝ* ^ (1 × p)) * ((«W^o» : Fin h → ℝ ^ (p × d))[i] : ℝ* ^ (p × d)) : ℝ* ^ (h × 1 × d)).sum 0 : ℝ* ^ (1 × d)) := by
-- proof
  simp only [sum_heads] at h₀ ⊢
  let W : Fin h → ℝ ^ (p × d) := «W^o»
  let A (n : ℕ) (i : Fin h) := (((Q[i][:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p)) * ((K[i][:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p))ᵀ + ((𝟙[n, n] : ℝ* ^ (n × n)).tril - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * ((V[i][:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p))
  let R (i : Fin h) := ((Q[i][n] : ℝ* ^ (1 × p)) * (Matrix.vstack
        ((K[i][:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p))
        (K[i][n] : ℝ* ^ (1 × p)))ᵀ).softmax * Matrix.vstack
        ((V[i][:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p))
        (V[i][n] : ℝ* ^ (1 × p))
  have exists_head (i : Fin h) (n : ℕ) : ∃ H : ℝ ^ (n × p), (H : ℝ* ^ (n × p)) ≈ A n i :=
    representative (Q[i][:n] : ℝ ^ (n × p)) (K[i][:n] : ℝ ^ (n × p)) (V[i][:n] : ℝ ^ (n × p))
  choose H hH using exists_head
  have step (i : Fin h) : (H i (n + 1) : ℝ* ^ (n + 1 × p)) ≈
    (H i n : ℝ* ^ (n × p)).vstack (R i) :=
    XEq_Vstack_MulSoftmaxMul_T_VstackGetS.All_XEq_MulSoftmax_Get_Slice
      (Z := H i) (Q := Q[i]) (K := K[i]) (V := V[i]) (hH i)
  intro t a
  let B (i : Fin h) := H i (n + 1) t
  refine ((h₀ (n + 1) t a).trans (project (A := A (n + 1)) (t := t) (B := B) W a (fun i j => (hH i (n + 1) t j).symm))).trans ?_
  if ht : t.val < n then
    simp only [Matrix.vstack, Matrix.of_apply, dite_eq_left ht]
    refine ((h₀ n ⟨t, ht⟩ a).trans (project (A := A n) (t := ⟨t, ht⟩) (B := B) W a ?_)).symm
    intro i j
    have hs := step i t j
    simp only [Matrix.vstack, Matrix.of_apply, dite_eq_left ht] at hs
    exact (hH i n ⟨t, ht⟩ j).symm.trans hs.symm
  else
    simp only [Matrix.vstack, Matrix.of_apply, dite_eq_right ht]
    refine (project (A := R) (t := ⟨t.val - n, by omega⟩) (B := B) W a ?_).symm
    intro i j
    have hs := step i t j
    simp only [Matrix.vstack, Matrix.of_apply, dite_eq_right ht] at hs
    exact hs.symm


-- created on 2026-12-30
