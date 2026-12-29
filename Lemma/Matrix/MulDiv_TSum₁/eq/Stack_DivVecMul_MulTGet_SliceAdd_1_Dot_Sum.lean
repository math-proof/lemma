import Def.Matrix.Function
import Instance.HDiv.Function.Type.Function
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.Transpose.Matrix.Matrix
import Instance.Transpose.FunctionFin_Function.FunctionFin_Function
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Notation.Transpose
import Def.Matrix_Fin.Matrix_Fin.Int
import Lemma.Matrix.MulDiv_TSum₁.eq.Stack_DivSumS
import Instance.CoeDep.FunctionFin_Function.Type.Matrix_Fin
import Lemma.Matrix.Sum_VecMulVecGetS.eq.MulT
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetGet_Slice0.eq.Get
open Matrix Finset List Vector
open scoped Matrix Transpose


/--
Each row of causal linear attention uses the key–value outer products
and keys summed through the current token. These two sums occupy an
r × p matrix and an r-vector regardless of the prefix length.

Q and K contain the features. The identity holds for any feature map.
One implementation over the reals applies shifted ELU (ELU plus one)
entrywise to queries and keys. This makes every causal row sum positive
when the feature dimension is positive.

See [Transformers are RNNs](https://arxiv.org/abs/2006.16236), §3.3.
-/
@[path]
private lemma main
  [Semifield α]
  {n r p : ℕ}
-- given
  (Q K : α ^ (n × r))
  (V : α ^ (n × p)) :
-- imply
  have : ∀ i : Fin n, Fact (Slice.length ⟨(0 : ℤ), ((i : ℕ) : ℤ) + 1, (1 : ℤ)⟩ n = (i : ℕ) + 1) := by
    intro i
    refine ⟨?_⟩
    exact (LengthSlice.eq.SubMin (n := (i : ℕ) + 1) (m := n) (j := 0)).trans (by have := i.isLt; omega)
  let A : α ^ (n × n) := (Q * Kᵀ).tril
  A / (A.sum₁ : Fin 1 → Fin n → α)ᵀ * V = [i < n]
    Q[i] ᵥ* ((K[:(i : ℕ) + 1] : α ^ ((i : ℕ) + 1 × r))ᵀ * (V[:(i : ℕ) + 1] : α ^ ((i : ℕ) + 1 × p))) / Q[i] ⬝ᵥ (K[:(i : ℕ) + 1] : α ^ ((i : ℕ) + 1 × r)).sum := by
-- proof
  intro _ A
  refine (MulDiv_TSum₁.eq.Stack_DivSumS (fun q k => q ⬝ᵥ k) Q K V).trans ?_
  apply congrArg Matrix.of
  funext i
  have hle : (i : ℕ) + 1 ≤ n := i.isLt
  have hget {d : ℕ} (X : α ^ (n × d)) (j : Fin ((i : ℕ) + 1)) :
    (X[:(i : ℕ) + 1] : α ^ ((i : ℕ) + 1 × d))[j] = X[j.castLE hle] := by
    have he : Slice.length ⟨0, ((i : ℕ) : ℤ) + 1, 1⟩ n = (i : ℕ) + 1 := Fact.out
    refine (Vector.GetCast.eq.Get.of.Eq.fun he X[:(i : ℕ) + 1] j).trans ?_
    refine (Vector.GetGet_Slice0.eq.Get.fun (b := (i : ℕ) + 1) X (j.cast he.symm)).trans ?_
    exact congrArg X (Fin.ext rfl)
  have hsum_ic {M : Type _} [AddCommMonoid M] (f : Fin n → M) :
    (∑ j : Fin ((i : ℕ) + 1), f (j.castLE hle)) = ∑ j ∈ Iic i, f j := by
    apply Finset.sum_bij (fun (j : Fin ((i : ℕ) + 1)) _ => j.castLE hle)
    ·
      intro j _
      simp only [mem_Iic, Fin.le_def, Fin.val_castLE]
      omega
    ·
      intros a _ b _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    ·
      intro j hj
      simp only [mem_Iic, Fin.le_def] at hj
      refine ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext rfl
    ·
      intros
      rfl
  erw [← vecMul_vecMul]
  unfold Function.sum
  erw [finsum_eq_sum_of_fintype, dotProduct_sum, vecMul_eq_sum]
  erw [← hsum_ic (fun j => Q[i] ⬝ᵥ K[j]), ← hsum_ic (fun j => (Q[i] ⬝ᵥ K[j]) • V[j])]
  simp only [← hget]
  rfl


-- created on 2026-12-25
-- updated on 2026-12-27
