import Def.Matrix_Fin.MatrixFin_FinAdd.Matrix_Fin
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Def.FunctionFin_Real.Matrix_Fin_Real
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Mathlib.Algebra.BigOperators.Fin
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lemma.Matrix.Dot.eq.Fun_MulGetS
import Instance.Transpose.Matrix.Matrix
import Instance.Transpose.Function_Matrix_Fin.Function_Matrix_Fin
import Notation.Transpose
import Instance.Add.Tensor
import Instance.Sub.Tensor
import Instance.Coe.Tensor.Tensor_Cons
import Instance.Coe.Matrix_Fin.Tensor
import Syntax.Term.Get_SliceSlice
import Def.Tensor.Tensor.Nat
import Lemma.Matrix.Sum_0.eq.Sum_MulGetS
import Instance.Coe.Tensor.Tensor
import Notation.Infixr.Dot
import Instance.Coe.Matrix_Fin_Function.Tensor
import Lemma.Matrix.XEq_Vstack_MulSoftmaxMul_T_VstackGetS.All_XEq_MulSoftmax_Get_Slice
import Lemma.Hyperreal.XEqMulS.of.XEq.Imp_XEqInvS
import Lemma.Hyperreal.XEqSumS.of.All_XEq.OrAll_NotInfinite
import Instance.Coe.Tensor.Function_Matrix_Fin
open Matrix Hyperreal
open scoped Matrix Transpose Matrix.BatchSlice
set_option maxHeartbeats 800000
attribute [-instance] instCoeNDArrayMatrix instCoeTorchTensorNil instCoeNDArrayTorchTensor instCoeBroadcastNDArray instCoeMatrixNDArray instCoeTensorMatrix


private lemma batch_mul
  [Mul α] [AddCommMonoid α]
  {h m k n : ℕ}
-- given
  (X : α ^ (h × m × k)) (Y : α ^ (h × k × n)) :
-- imply
  (X ⬝ Y : Torch.Tensor α [h, m, n]) =
    ((fun i : Fin h => (X : Fin h → α ^ (m × k))[i] * (Y : Fin h → α ^ (k × n))[i]) : α ^ (h × m × n)) :=
-- proof
  congrArg (fun B : Fin h → α ^ (m × n) => (B : α ^ (h × m × n)))
    (Dot.eq.Fun_MulGetS (X : Fin h → α ^ (m × k)) (Y : Fin h → α ^ (k × n)))

private lemma prefix_succ
  {n p : ℕ}
-- given
  (K : ℕ → Fin p → ℝ) :
-- imply
  ((K[:(n + 1 : ℕ)] : ℝ ^ (n + 1 × p)) : ℝ* ^ (n + 1 × p)) =
    Matrix.vstack ((K[:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p)) (K[n] : ℝ* ^ (1 × p)) := by
-- proof
  ext i j
  if hi : i.val < n then
    simp only [Matrix.vstack, Matrix.of_apply, dite_eq_left hi]
    rfl
  else
    simp only [Matrix.vstack, Matrix.of_apply, dite_eq_right hi]
    change (K i.val j : ℝ*) = (K n j : ℝ*)
    rw [show i.val = n by omega]

private lemma representative
  {n p : ℕ}
-- given
  (Q K V : ℝ ^ (n × p)) :
-- imply
  ∃ H : ℝ ^ (n × p), (H : ℝ* ^ (n × p)) ≈
    ((Q : ℝ* ^ (n × p)) * (K : ℝ* ^ (n × p))ᵀ - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).tril) * ∞).softmax * (V : ℝ* ^ (n × p)) := by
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
The slice `Q[:, n:n + 1]` keeps a single query row per head. The key and value
prefixes include the current token. Softmax normalizes over token positions,
then the output projection and sum over heads produce one new row.
Earlier output rows are preserved up to infinitesimal error. The query
already includes the attention scale.

MHA improves expressive flexibility by letting different feature subspaces
use different attention distributions simultaneously. At fixed model width, explicitly storing all attention
matrices for a sequence of length n requires h × n × n entries across h heads,
compared with n × n for a single head. This intermediate storage is separate
from the KV cache.
-/
@[path]
private lemma main
  {n h p d : ℕ}
  {Z : (n : ℕ) → ℝ ^ (n × d)}
  {Q K V : Fin h → ℕ → Fin p → ℝ}
  {«W^o» : ℝ ^ (h × p × d)}
-- given
  (h₀ : ∀ n, (Z n : ℝ* ^ (n × d)) ≈
    (((((((Q[:, :n] : ℝ ^ (h × n × p)) : ℝ* ^ (h × n × p)) ⬝ ((K[:, :n]ᵀ : ℝ ^ (h × p × n)) : ℝ* ^ (h × p × n)) : ℝ* ^ (h × n × n)) - ((((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).tril) * ∞ : ℝ* ^ (n × n)) : ℝ* ^ (h × n × n))).softmax ⬝ ((V[:, :n] : ℝ ^ (h × n × p)) : ℝ* ^ (h × n × p)) : ℝ* ^ (h × n × p)) ⬝ («W^o» : ℝ* ^ (h × p × d))).sum 0 : ℝ* ^ (n × d))) :
-- imply
  (Z (n + 1) : ℝ* ^ (n + 1 × d)) ≈
    (Z n : ℝ* ^ (n × d)).vstack
      ((((((Q[:, n:n + 1] : ℝ ^ (h × 1 × p)) : ℝ* ^ (h × 1 × p)) ⬝ ((K[:, :n + 1]ᵀ : ℝ ^ (h × p × n + 1)) : ℝ* ^ (h × p × n + 1)) : ℝ* ^ (h × 1 × n + 1)).softmax ⬝ ((V[:, :n + 1] : ℝ ^ (h × n + 1 × p)) : ℝ* ^ (h × n + 1 × p)) : ℝ* ^ (h × 1 × p)) ⬝ («W^o» : ℝ* ^ (h × p × d))).sum 0 : ℝ* ^ (1 × d)) := by
-- proof
  simp only [Sum_0.eq.Sum_MulGetS] at h₀ ⊢
  conv at h₀ =>
    intro m
    rw [batch_mul (α := ℝ*) (h := h) (m := m) (n := p) (k := m), batch_mul (α := ℝ*) (h := h) (m := m) (k := p) (n := m)]
  rw [batch_mul (α := ℝ*) (h := h) (m := 1) (n := p) (k := n + 1), batch_mul (α := ℝ*) (h := h) (m := 1) (n := n + 1) (k := p)]
  let W : Fin h → ℝ ^ (p × d) := «W^o»
  let A (n : ℕ) (i : Fin h) := (((Q[i][:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p)) * ((K[i][:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p))ᵀ - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).tril) * ∞).softmax * ((V[i][:n] : ℝ ^ (n × p)) : ℝ* ^ (n × p))
  let R (i : Fin h) := ((Q[i][n] : ℝ* ^ (1 × p)) * ((K[i][:(n + 1 : ℕ)] : ℝ ^ (n + 1 × p)) : ℝ* ^ (n + 1 × p))ᵀ).softmax * ((V[i][:(n + 1 : ℕ)] : ℝ ^ (n + 1 × p)) : ℝ* ^ (n + 1 × p))
  have exists_head (i : Fin h) (n : ℕ) : ∃ H : ℝ ^ (n × p), (H : ℝ* ^ (n × p)) ≈ A n i :=
    representative (Q[i][:n] : ℝ ^ (n × p)) (K[i][:n] : ℝ ^ (n × p)) (V[i][:n] : ℝ ^ (n × p))
  choose H hH using exists_head
  have step (i : Fin h) : (H i (n + 1) : ℝ* ^ (n + 1 × p)) ≈
    (H i n : ℝ* ^ (n × p)).vstack (R i) := by
    simp only [R, prefix_succ]
    exact XEq_Vstack_MulSoftmaxMul_T_VstackGetS.All_XEq_MulSoftmax_Get_Slice
      (n := n) (Z := H i) (Q := Q[i]) (K := K[i]) (V := V[i]) (hH i)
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

/--
Full-context causal multi-query attention (MQA) uses one shared key and
value cache for all query heads. Each head attends to the same prefix,
including the new token, with its own scaled query. Summing the projected
head outputs gives the new row. Earlier rows agree up to infinitesimal error.

For h query heads of width p and a prefix of n tokens, MQA reduces the
per-layer KV cache for one sequence from 2hnp entries to 2np. Sharing
the cache can reduce memory traffic and speed up bandwidth-bound decoding.
The same memory budget can then support longer contexts or larger batches.
Each query head still computes its own attention scores.

Sharing the key and value projections also reduces the parameter count,
but limits how independently heads can represent information and may affect
model quality. Grouped-query attention (GQA) offers a middle ground by
sharing keys and values within groups of query heads.
-/
@[path]
private lemma mqa
  {n h p d : ℕ}
  {Z : (n : ℕ) → ℝ ^ (n × d)}
  {Q : Fin h → ℕ → Fin p → ℝ}
  {K V : ℕ → Fin p → ℝ}
  {«W^o» : ℝ ^ (h × p × d)}
-- given
  (h₀ : ∀ n, (Z n : ℝ* ^ (n × d)) ≈
    (((((((Q[:, :n] : ℝ ^ (h × n × p)) : ℝ* ^ (h × n × p)) ⬝ (((K[:n] : ℝ ^ (n × p))ᵀ : ℝ ^ (h × p × n)) : ℝ* ^ (h × p × n)) : ℝ* ^ (h × n × n)) - ((((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).tril) * ∞ : ℝ* ^ (n × n)) : ℝ* ^ (h × n × n))).softmax ⬝ (((V[:n] : ℝ ^ (n × p)) : ℝ ^ (h × n × p)) : ℝ* ^ (h × n × p)) : ℝ* ^ (h × n × p)) ⬝ («W^o» : ℝ* ^ (h × p × d))).sum 0 : ℝ* ^ (n × d))) :
-- imply
  (Z (n + 1) : ℝ* ^ (n + 1 × d)) ≈
    (Z n : ℝ* ^ (n × d)).vstack
      ((((((Q[:, n:n + 1] : ℝ ^ (h × 1 × p)) : ℝ* ^ (h × 1 × p)) ⬝ (((K[:(n + 1 : ℕ)] : ℝ ^ (n + 1 × p))ᵀ : ℝ ^ (h × p × n + 1)) : ℝ* ^ (h × p × n + 1)) : ℝ* ^ (h × 1 × n + 1)).softmax ⬝ (((V[:(n + 1 : ℕ)] : ℝ ^ (n + 1 × p)) : ℝ ^ (h × n + 1 × p)) : ℝ* ^ (h × n + 1 × p)) : ℝ* ^ (h × 1 × p)) ⬝ («W^o» : ℝ* ^ (h × p × d))).sum 0 : ℝ* ^ (1 × d)) :=
-- proof
  main (n := n) (Z := Z) (Q := Q) (K := fun _ => K) (V := fun _ => V) («W^o» := «W^o») h₀

private lemma lift_product
  {n r p : ℕ}
-- given
  (A : ℝ ^ (n × r)) (B : ℝ ^ (r × p)) :
-- imply
  ((A * B : ℝ ^ (n × p)) : ℝ* ^ (n × p)) =
    (A : ℝ* ^ (n × r)) * (B : ℝ* ^ (r × p)) := by
-- proof
  ext i j
  change Hyperreal.coeRingHom (∑ k, A i k * B k j) = ∑ k, Hyperreal.coeRingHom (A i k) * Hyperreal.coeRingHom (B k j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => Hyperreal.coeRingHom.map_mul _ _

private lemma absorb
  {n p r d : ℕ}
-- given
  (Q : ℝ ^ (n × p)) (C : ℝ ^ (n × r))
  (U V : ℝ ^ (r × p)) (W : ℝ ^ (p × d)) (M : ℝ* ^ (n × n)) :
-- imply
  ((Q : ℝ* ^ (n × p)) * ((C * U : ℝ ^ (n × p)) : ℝ* ^ (n × p))ᵀ - M).softmax * ((C * V : ℝ ^ (n × p)) : ℝ* ^ (n × p)) * (W : ℝ* ^ (p × d)) =
  (((Q * Uᵀ : ℝ ^ (n × r)) : ℝ* ^ (n × r)) * (C : ℝ* ^ (n × r))ᵀ - M).softmax * (C : ℝ* ^ (n × r)) * ((V * W : ℝ ^ (r × d)) : ℝ* ^ (r × d)) := by
-- proof
  simp only [lift_product, Matrix.mul_assoc]
  have ht : ((C : ℝ* ^ (n × r)) * (U : ℝ* ^ (r × p)))ᵀ = ((Uᵀ : ℝ ^ (p × r)) : ℝ* ^ (p × r)) * (C : ℝ* ^ (n × r))ᵀ :=
    Matrix.transpose_mul (C : ℝ* ^ (n × r)) (U : ℝ* ^ (r × p))
  rw [ht]

/--
Causal multi-head latent attention (MLA) with a shared latent cache, before
adding the decoupled positional term. Each head reconstructs keys and values
from the same latent rows. Absorbing the key projection into the query and
the value projection into the output weights gives the same new row up to
infinitesimal error. Only the latent prefix and the new latent row are needed
for the attention step. Queries already include the attention scale.

See [DeepSeek-V2, §2.1](https://arxiv.org/html/2405.04434v5#S2.SS1)
for joint KV compression and weight absorption. Full MLA also caches a
separate positional key for decoupled RoPE.
-/
@[path]
private lemma mla
  {n h p r d : ℕ}
  {Z : (n : ℕ) → ℝ ^ (n × d)}
  {Q : Fin h → ℕ → Fin p → ℝ}
  {C : ℕ → Fin r → ℝ}
  {«W^k» «W^v» : ℝ ^ (h × r × p)}
  {«W^o» : ℝ ^ (h × p × d)}
-- given
  (h₀ : ∀ n, (Z n : ℝ* ^ (n × d)) ≈
    (((((((Q[:, :n] : ℝ ^ (h × n × p)) : ℝ* ^ (h × n × p)) ⬝ (((fun i : Fin h => ((C[:n] : ℝ ^ (n × r)) * («W^k» : Fin h → ℝ ^ (r × p))[i])ᵀ) : ℝ ^ (h × p × n)) : ℝ* ^ (h × p × n)) : ℝ* ^ (h × n × n)) - ((((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).tril) * ∞ : ℝ* ^ (n × n)) : ℝ* ^ (h × n × n))).softmax ⬝ (((fun i : Fin h => (C[:n] : ℝ ^ (n × r)) * («W^v» : Fin h → ℝ ^ (r × p))[i]) : ℝ ^ (h × n × p)) : ℝ* ^ (h × n × p)) : ℝ* ^ (h × n × p)) ⬝ («W^o» : ℝ* ^ (h × p × d))).sum 0 : ℝ* ^ (n × d))) :
-- imply
  let Q' (i : Fin h) (t : ℕ) := Q[i][t] ᵥ* («W^k» : Fin h → ℝ ^ (r × p))[i]ᵀ
  let W' : ℝ ^ (h × r × d) := fun i : Fin h => («W^v» : Fin h → ℝ ^ (r × p))[i] * («W^o» : Fin h → ℝ ^ (p × d))[i]
  (Z (n + 1) : ℝ* ^ (n + 1 × d)) ≈
    (Z n : ℝ* ^ (n × d)).vstack
      ((((((Q'[:, n:n + 1] : ℝ ^ (h × 1 × r)) : ℝ* ^ (h × 1 × r)) ⬝ (((C[:(n + 1 : ℕ)] : ℝ ^ (n + 1 × r))ᵀ : ℝ ^ (h × r × n + 1)) : ℝ* ^ (h × r × n + 1)) : ℝ* ^ (h × 1 × n + 1)).softmax ⬝ (((C[:(n + 1 : ℕ)] : ℝ ^ (n + 1 × r)) : ℝ ^ (h × n + 1 × r)) : ℝ* ^ (h × n + 1 × r)) : ℝ* ^ (h × 1 × r)) ⬝ (W' : ℝ* ^ (h × r × d))).sum 0 : ℝ* ^ (1 × d)) := by
-- proof
  intro Q' W'
  apply mqa (Q := Q') (K := C) (V := C) («W^o» := W')
  intro t
  specialize h₀ t
  simp only [Sum_0.eq.Sum_MulGetS] at h₀ ⊢
  rw [batch_mul (α := ℝ*) (h := h) (m := t) (n := p) (k := t), batch_mul (α := ℝ*) (h := h) (m := t) (k := p) (n := t)] at h₀
  rw [batch_mul (α := ℝ*) (h := h) (m := t) (n := r) (k := t), batch_mul (α := ℝ*) (h := h) (m := t) (k := r) (n := t)]
  refine Eq.mp (congrArg (fun A : ℝ* ^ (t × d) => (Z t : ℝ* ^ (t × d)) ≈ A) ?_) h₀
  refine Finset.sum_congr rfl fun i _ => ?_
  exact absorb (Q[i][:t] : ℝ ^ (t × p)) (C[:t] : ℝ ^ (t × r))
    («W^k» : Fin h → ℝ ^ (r × p))[i] («W^v» : Fin h → ℝ ^ (r × p))[i]
    («W^o» : Fin h → ℝ ^ (p × d))[i]
    ((((𝟙[t, t] : ℝ* ^ (t × t)) - (𝟙[t, t] : ℝ* ^ (t × t)).tril) * ∞))

private lemma append_scores
  {m n p s : ℕ}
-- given
  (A : ℝ ^ (m × p)) (B : ℝ ^ (n × p))
  (R : ℝ ^ (m × s)) (T : ℝ ^ (n × s)) :
-- imply
  ((Matrix.of fun i => A[i] ++ R[i]) : ℝ ^ (m × p + s)) * ((Matrix.of fun i => B[i] ++ T[i]) : ℝ ^ (n × p + s))ᵀ =
    A * Bᵀ + R * Tᵀ := by
-- proof
  ext i j
  change (∑ k : Fin (p + s), Fin.append A[i] R[i] k * Fin.append B[j] T[j] k) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

private lemma read_latent
  {m n r s d : ℕ}
-- given
  (A : ℝ* ^ (m × n)) (C : ℝ ^ (n × r)) (T : ℝ ^ (n × s)) (W : ℝ ^ (r × d)) :
-- imply
  A * (((Matrix.of fun i => C[i] ++ T[i]) : ℝ ^ (n × r + s)) : ℝ* ^ (n × r + s)) * ((Matrix.of ((fun i : Fin r => W[i]) ++ (0 : Fin s → Fin d → ℝ)) : ℝ ^ (r + s × d)) : ℝ* ^ (r + s × d)) =
    A * (C : ℝ* ^ (n × r)) * (W : ℝ* ^ (r × d)) := by
-- proof
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← lift_product, ← lift_product]
  congr 2
  apply congrArg (fun Y : ℝ ^ (n × d) => (Y : ℝ* ^ (n × d)))
  ext i j
  change (∑ k : Fin (r + s), Fin.append C[i] T[i] k * Fin.append (fun a => W[a]) (0 : Fin s → Fin d → ℝ) k j) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

private lemma absorb_rotary
  {n p v r s d : ℕ}
-- given
  (Q : ℝ ^ (n × p)) (C : ℝ ^ (n × r))
  (U : ℝ ^ (r × p)) (V : ℝ ^ (r × v)) (W : ℝ ^ (v × d)) (R T : ℝ ^ (n × s)) (M : ℝ* ^ (n × n)) :
-- imply
  ((((Matrix.of fun i => Q[i] ++ R[i]) : ℝ ^ (n × p + s)) : ℝ* ^ (n × p + s)) * (((Matrix.of fun i => (C * U)[i] ++ T[i]) : ℝ ^ (n × p + s)) : ℝ* ^ (n × p + s))ᵀ - M).softmax * ((C * V : ℝ ^ (n × v)) : ℝ* ^ (n × v)) * (W : ℝ* ^ (v × d)) =
    ((((Matrix.of fun i => (Q * Uᵀ)[i] ++ R[i]) : ℝ ^ (n × r + s)) : ℝ* ^ (n × r + s)) * (((Matrix.of fun i => C[i] ++ T[i]) : ℝ ^ (n × r + s)) : ℝ* ^ (n × r + s))ᵀ - M).softmax * (C : ℝ* ^ (n × r)) * ((V * W : ℝ ^ (r × d)) : ℝ* ^ (r × d)) := by
-- proof
  have hs {k : ℕ} (A B : ℝ ^ (n × k)) :
    (A : ℝ* ^ (n × k)) * (B : ℝ* ^ (n × k))ᵀ = ((A * Bᵀ : ℝ ^ (n × n)) : ℝ* ^ (n × n)) :=
    (lift_product A Bᵀ).symm
  have ht : (C * U)ᵀ = Uᵀ * Cᵀ := Matrix.transpose_mul C U
  rw [hs, hs, append_scores, append_scores, ht, Q.mul_assoc, lift_product C V, lift_product V W]
  simp only [Matrix.mul_assoc]

private lemma hstack_rows
  {n p s : ℕ}
-- given
  (A : ℝ ^ (n × p)) (B : ℝ ^ (n × s)) :
-- imply
  A.hstack B = (Matrix.of fun i => A[i] ++ B[i]) := by
-- proof
  ext i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [Matrix.hstack, HAppend.hAppend, k.isLt]
  · simp [Matrix.hstack, HAppend.hAppend]

private lemma vstack_rows
  {n p s : ℕ}
-- given
  (A : ℝ ^ (n × p)) (B : ℝ ^ (n × s)) :
-- imply
  (Aᵀ).vstack Bᵀ = (Matrix.of fun i => A[i] ++ B[i])ᵀ := by
-- proof
  rw [← hstack_rows]
  rfl

/--
Full-context causal multi-head latent attention (MLA) with decoupled RoPE.
The positional queries R are head-specific and the positional key T is shared.
At each position the same rotary matrix acts on both. Queries include the
attention scale for the combined content and positional widths.

R and T use the split-half layout after the patch reorders adjacent pairs.
C denotes the normalized KV latent. The Python patch caches expanded keys
and values. The recurrence below caches one latent row and one rotated
positional key per token.
It absorbs the key projection into the content query and the value projection
into the output weights. Only the latent rows contribute values. The positional
coordinates affect the softmax weights through a separate dot product.

See [DeepSeek-V2, §2.1.3, equations 14–19](https://arxiv.org/html/2405.04434v5#S2.SS1.SSS3).
-/
@[path]
private lemma mla_rope
  {n h p v r b d : ℕ}
  {Z : (n : ℕ) → ℝ ^ (n × d)}
  {Q : Fin h → ℕ → Fin p → ℝ}
  {C : ℕ → Fin r → ℝ}
  {R : Fin h → ℕ → Fin (b + b) → ℝ}
  {T : ℕ → Fin (b + b) → ℝ}
  {θ : ℕ → Fin b → ℝ}
  {«W^k» : ℝ ^ (h × r × p)}
  {«W^v» : ℝ ^ (h × r × v)}
  {«W^o» : ℝ ^ (h × v × d)}
-- given
  (h₀ : ∀ n, (Z n : ℝ* ^ (n × d)) ≈
    ((((((([i < h] (Q[i][:n] : ℝ ^ (n × p)).hstack ([j < n] (θ[j].rotary *ᵥ R[i][j])) : ℝ ^ (h × n × p + (b + b))) : ℝ* ^ (h × n × p + (b + b))) ⬝ (([i < h] ((((C[:n] : ℝ ^ (n × r)) : ℝ ^ (h × n × r)) ⬝ «W^k» : Fin h → ℝ ^ (n × p))[i]ᵀ).vstack ([j < n] (θ[j].rotary *ᵥ T[j]) : ℝ ^ (n × b + b))ᵀ : ℝ ^ (h × p + (b + b) × n)) : ℝ* ^ (h × p + (b + b) × n)) : ℝ* ^ (h × n × n)) - ((((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).tril) * ∞ : ℝ* ^ (n × n)) : ℝ* ^ (h × n × n))).softmax ⬝ ((((C[:n] : ℝ ^ (n × r)) : ℝ ^ (h × n × r)) ⬝ «W^v» : ℝ ^ (h × n × v)) : ℝ* ^ (h × n × v)) : ℝ* ^ (h × n × v)) ⬝ («W^o» : ℝ* ^ (h × v × d))).sum 0 : ℝ* ^ (n × d))) :
-- imply
  (Z (n + 1) : ℝ* ^ (n + 1 × d)) ≈
    (Z n : ℝ* ^ (n × d)).vstack
      (((((([i < h] ((Q[:, n:n + 1] : ℝ ^ (h × 1 × p)) ⬝ ((«W^k» : Fin h → ℝ ^ (r × p))ᵀ : ℝ ^ (h × p × r)) : Fin h → ℝ ^ (1 × r))[i].hstack ((θ[n].rotary *ᵥ R[i][n] : Fin (b + b) → ℝ) : Fin 1 → Fin (b + b) → ℝ) : ℝ ^ (h × 1 × r + (b + b))) : ℝ* ^ (h × 1 × r + (b + b))) ⬝ (((C[:(n + 1 : ℕ)] : ℝ ^ (n + 1 × r))ᵀ.vstack ([t < n + 1] (θ[t].rotary *ᵥ T[t]) : ℝ ^ (n + 1 × b + b))ᵀ : ℝ ^ (h × r + (b + b) × n + 1)) : ℝ* ^ (h × r + (b + b) × n + 1)) : ℝ* ^ (h × 1 × n + 1)).softmax ⬝ (((C[:(n + 1 : ℕ)] : ℝ ^ (n + 1 × r)) : ℝ ^ (h × n + 1 × r)) : ℝ* ^ (h × n + 1 × r)) : ℝ* ^ (h × 1 × r)) ⬝ ((«W^v» ⬝ «W^o» : ℝ ^ (h × r × d)) : ℝ* ^ (h × r × d))).sum 0 : ℝ* ^ (1 × d)) := by
-- proof
  let Q' (i : Fin h) (t : ℕ) := Q[i][t] ᵥ* («W^k» : Fin h → ℝ ^ (r × p))[i]ᵀ ++ θ[t].rotary *ᵥ R[i][t]
  let K' (t : ℕ) := C[t] ++ θ[t].rotary *ᵥ T[t]
  let W' : ℝ ^ (h × r × d) := fun i : Fin h => («W^v» : Fin h → ℝ ^ (r × v))[i] * («W^o» : Fin h → ℝ ^ (v × d))[i]
  have hq (n : ℕ) : ([i < h] (Q[i][:n] : ℝ ^ (n × p)).hstack ([j < n] (θ[j].rotary *ᵥ R[i][j])) : ℝ ^ (h × n × p + (b + b))) =
      ((fun i : Fin h => Matrix.of fun j : Fin n => Q[i][j] ++ θ[j].rotary *ᵥ R[i][j]) : ℝ ^ (h × n × p + (b + b))) := by
    apply congrArg (fun X : Fin h → ℝ ^ (n × p + (b + b)) => (X : ℝ ^ (h × n × p + (b + b))))
    funext i
    exact hstack_rows (Q[i][:n] : ℝ ^ (n × p)) ([j < n] (θ[j].rotary *ᵥ R[i][j]))
  have hk (n : ℕ) : ([i < h] ((((C[:n] : ℝ ^ (n × r)) : ℝ ^ (h × n × r)) ⬝ «W^k» : Fin h → ℝ ^ (n × p))[i]ᵀ).vstack ([j < n] (θ[j].rotary *ᵥ T[j]) : ℝ ^ (n × b + b))ᵀ : ℝ ^ (h × p + (b + b) × n)) =
      ((fun i : Fin h => (Matrix.of fun j : Fin n => C[j] ᵥ* («W^k» : Fin h → ℝ ^ (r × p))[i] ++ θ[j].rotary *ᵥ T[j])ᵀ) : ℝ ^ (h × p + (b + b) × n)) := by
    rw [batch_mul (α := ℝ) (h := h) (m := n) (k := r) (n := p)]
    apply congrArg (fun X : Fin h → ℝ ^ (p + (b + b) × n) => (X : ℝ ^ (h × p + (b + b) × n)))
    funext i
    exact vstack_rows ((C[:n] : ℝ ^ (n × r)) * («W^k» : Fin h → ℝ ^ (r × p))[i]) ([j < n] (θ[j].rotary *ᵥ T[j]))
  have hq' : ([i < h] ((Q[:, n:n + 1] : ℝ ^ (h × 1 × p)) ⬝ ((«W^k» : Fin h → ℝ ^ (r × p))ᵀ : ℝ ^ (h × p × r)) : Fin h → ℝ ^ (1 × r))[i].hstack ((θ[n].rotary *ᵥ R[i][n] : Fin (b + b) → ℝ) : Fin 1 → Fin (b + b) → ℝ) : ℝ ^ (h × 1 × r + (b + b))) =
      (Q'[:, n:n + 1] : ℝ ^ (h × 1 × r + (b + b))) := by
    rw [batch_mul (α := ℝ) (h := h) (m := 1) (k := p) (n := r)]
    apply congrArg (fun X : Fin h → ℝ ^ (1 × r + (b + b)) => (X : ℝ ^ (h × 1 × r + (b + b))))
    funext i
    exact hstack_rows ((Q[:, n:n + 1][i] : ℝ ^ (1 × p)) * («W^k» : Fin h → ℝ ^ (r × p))[i]ᵀ)
      (Matrix.of fun _ : Fin 1 => θ[n].rotary *ᵥ R[i][n])
  have hk' : ((C[:(n + 1 : ℕ)] : ℝ ^ (n + 1 × r))ᵀ.vstack ([t < n + 1] (θ[t].rotary *ᵥ T[t]) : ℝ ^ (n + 1 × b + b))ᵀ : ℝ ^ (h × r + (b + b) × n + 1)) =
      ((K'[:(n + 1 : ℕ)] : ℝ ^ (n + 1 × r + (b + b)))ᵀ : ℝ ^ (h × r + (b + b) × n + 1)) := by
    rw [vstack_rows]
    rfl
  rw [congrArg (fun X : ℝ ^ (h × 1 × r + (b + b)) => (X : ℝ* ^ (h × 1 × r + (b + b)))) hq', congrArg (fun X : ℝ ^ (h × r + (b + b) × n + 1) => (X : ℝ* ^ (h × r + (b + b) × n + 1))) hk', batch_mul (α := ℝ) (h := h) (m := r) (k := v) (n := d)]
  let P : ℝ ^ (h × r + (b + b) × d) := fun i : Fin h =>
    (Matrix.of ((fun a : Fin r => (W' : Fin h → ℝ ^ (r × d))[i][a]) ++ (0 : Fin (b + b) → Fin d → ℝ)) : ℝ ^ (r + (b + b) × d))
  have step := @mqa n h (r + (b + b)) d Z Q' K' K' P
  specialize step ?_
  ·
    intro t
    specialize h₀ t
    rw [congrArg (fun X : ℝ ^ (h × t × p + (b + b)) => (X : ℝ* ^ (h × t × p + (b + b)))) (hq t), congrArg (fun X : ℝ ^ (h × p + (b + b) × t) => (X : ℝ* ^ (h × p + (b + b) × t))) (hk t), batch_mul (α := ℝ) (h := h) (m := t) (k := r) (n := v)] at h₀
    simp only [Sum_0.eq.Sum_MulGetS] at h₀ ⊢
    rw [batch_mul (α := ℝ*) (h := h) (m := t) (n := v) (k := t), batch_mul (α := ℝ*) (h := h) (m := t) (k := p + (b + b)) (n := t)] at h₀
    rw [batch_mul (α := ℝ*) (h := h) (m := t) (n := r + (b + b)) (k := t), batch_mul (α := ℝ*) (h := h) (m := t) (k := r + (b + b)) (n := t)]
    refine Eq.mp (congrArg (fun A : ℝ* ^ (t × d) => (Z t : ℝ* ^ (t × d)) ≈ A) ?_) h₀
    refine Finset.sum_congr rfl fun i _ => ?_
    let A := (Q[i][:t] : ℝ ^ (t × p))
    let B := (C[:t] : ℝ ^ (t × r))
    let U := («W^k» : Fin h → ℝ ^ (r × p))[i]
    let V := («W^v» : Fin h → ℝ ^ (r × v))[i]
    let W := («W^o» : Fin h → ℝ ^ (v × d))[i]
    let S : ℝ ^ (t × b + b) := fun j => θ[j].rotary *ᵥ R[i][j]
    let L : ℝ ^ (t × b + b) := fun j => θ[j].rotary *ᵥ T[j]
    let M := (((𝟙[t, t] : ℝ* ^ (t × t)) - (𝟙[t, t] : ℝ* ^ (t × t)).tril) * ∞)
    let D := ((Q'[i][:t] : ℝ ^ (t × r + (b + b))) : ℝ* ^ (t × r + (b + b)))
    let E := ((K'[:t] : ℝ ^ (t × r + (b + b))) : ℝ* ^ (t × r + (b + b)))
    exact (absorb_rotary A B U V W S L M).trans (read_latent (D * Eᵀ - M).softmax B L (V * W)).symm
  simp only [Sum_0.eq.Sum_MulGetS] at step ⊢
  rw [batch_mul (α := ℝ*) (h := h) (m := 1) (n := r + (b + b)) (k := n + 1)] at step
  rw [batch_mul (α := ℝ*) (h := h) (m := 1) (n := r) (k := n + 1)]
  refine Eq.mp (congrArg (fun A : ℝ* ^ (1 × d) => (Z (n + 1) : ℝ* ^ (n + 1 × d)) ≈ (Z n : ℝ* ^ (n × d)).vstack A) ?_) step
  refine Finset.sum_congr rfl fun i _ => ?_
  let L : ℝ ^ (n + 1 × b + b) := fun j => θ[j].rotary *ᵥ T[j]
  let A := ((((Q'[:, n:n + 1] : ℝ ^ (h × 1 × r + (b + b))) : ℝ* ^ (h × 1 × r + (b + b))) ⬝ (((K'[:(n + 1 : ℕ)] : ℝ ^ (n + 1 × r + (b + b)))ᵀ : ℝ ^ (h × r + (b + b) × n + 1)) : ℝ* ^ (h × r + (b + b) × n + 1)) : ℝ* ^ (h × 1 × n + 1)).softmax : Fin h → ℝ* ^ (1 × n + 1))[i]
  exact read_latent A (C[:(n + 1 : ℕ)] : ℝ ^ (n + 1 × r)) L (W' : Fin h → ℝ ^ (r × d))[i]


-- created on 2026-12-30
-- updated on 2027-01-02
