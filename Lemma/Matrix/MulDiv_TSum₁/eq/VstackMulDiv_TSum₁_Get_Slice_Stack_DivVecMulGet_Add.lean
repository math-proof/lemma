import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.CoeDep.Matrix_Fin.Type.Matrix_Fin
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
import Instance.HDiv.Function.Type.Function
import Def.Matrix.Function
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.Transpose.Matrix.Matrix
import Instance.Transpose.FunctionFin_Function.FunctionFin_Function
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Notation.Transpose
import Lemma.Matrix.MulDiv_TSum₁.eq.Stack_DivVecMul_MulTGet_SliceAdd_1_Dot_Sum
import Lemma.Finset.SumIic.eq.AddSumIio_SumIcc.of.Le
open Matrix Finset List Vector
open scoped Matrix Transpose


/--
Chunkwise parallel linear attention gives the same output as full causal
linear attention for any split at row k.

For each half-open interval, S sums the key–value outer products and Z sums
the keys. The state of the first k rows and the local prefix states of the
next chunk can be computed independently. Each query in that chunk adds
its local prefix state to the shared state before normalizing.
-/
@[path]
private lemma main
  [Semifield α]
  {n r p : ℕ}
-- given
  (k : Fin n)
  (Q K : α ^ (n × r))
  (V : α ^ (n × p)) :
-- imply
  have : ∀ s : Fin (n + 1), Fact (Slice.length ⟨0, (s : ℤ), 1⟩ n = s.val) := by
    intro s
    exact ⟨by simpa [min_eq_left (Nat.le_of_lt_succ s.isLt)] using LengthSlice.eq.SubMin s.val n 0⟩
  let : CoeDep ℕ n (Fin (n + 1)) := ⟨⟨n, Nat.lt_succ_self n⟩⟩
  let : CoeDep (Fin n) k (Fin (n + 1)) := ⟨⟨k, Nat.lt_succ_of_lt k.isLt⟩⟩
  let A (s : Fin (n + 1)) : α ^ (s × s) :=
    ((Q[:s] : α ^ (s × r)) * (K[:s] : α ^ (s × r))ᵀ).tril
  have : Fact (Slice.length ⟨0, (k : ℤ), 1⟩ n = k.val) := ⟨by simpa [min_eq_left k.isLt.le] using LengthSlice.eq.SubMin k.val n 0⟩
  have : Fact (k.val + (n - k.val) = n) := ⟨Nat.add_sub_of_le k.isLt.le⟩
  let S (a b : ℕ) := (K[a:b] : α ^ (_ × r))ᵀ * (V[a:b] : α ^ (_ × p))
  let Z (a b : ℕ) := K[a:b].sum
  A n / ((A n).sum₁ : Fin 1 → Fin n → α)ᵀ * V =
    (Matrix.vstack
      (A k / ((A k).sum₁ : Fin 1 → Fin k → α)ᵀ * (V[:k] : α ^ (k × p)))
      ([i < n - k]
        Q[(k : ℕ) + (i : ℕ)]'(by omega) ᵥ* (S 0 k + S k ((k : ℕ) + (i : ℕ) + 1)) / Q[(k : ℕ) + (i : ℕ)]'(by omega) ⬝ᵥ (Z 0 k + Z k ((k : ℕ) + (i : ℕ) + 1))) :
      α ^ (n × p)) := by
-- proof
  intro hslen _ _ A _ _ S Z
  have : Fact (Slice.length ⟨0, (n : ℤ), 1⟩ n = n) := hslen (Fin.last n)
  let F (i : Fin n) :=
    Q[i] ᵥ* (S 0 k + S k ((i : ℕ) + 1)) / Q[i] ⬝ᵥ (Z 0 k + Z k ((i : ℕ) + 1))
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le k.isLt.le)]
  funext i
  have hslice {M : Type _} [AddCommMonoid M] (f : (Fin r → α) → (Fin p → α) → M)
    (a b : ℕ) (s : Finset (Fin n)) (hs : ∀ j : Fin n, j ∈ s ↔ a ≤ j.val ∧ j.val < b) :
    (∑ j, f (K[a:b] j) (V[a:b] j)) = ∑ j ∈ s, f K[j] V[j] := by
    apply Finset.sum_bij (fun j _ => (⟨a + j.val, by have hj := j.isLt; simp only [LengthSlice.eq.SubMin] at hj; omega⟩ : Fin n))
    ·
      intro j _
      rw [hs]
      have hj := j.isLt
      simp only [LengthSlice.eq.SubMin] at hj
      simp only
      omega
    ·
      intro x _ y _ he
      exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val n) he))
    ·
      intro j hj
      rw [hs] at hj
      refine ⟨⟨j.val - a, by simp only [LengthSlice.eq.SubMin]; omega⟩, mem_univ _, ?_⟩
      exact Fin.ext (Nat.add_sub_of_le hj.1)
    ·
      intro j _
      rw [GetGet_Slice.eq.Get_Add.fun K j, GetGet_Slice.eq.Get_Add.fun V j]
      rfl
  have hget {s d : ℕ} [Fact (Slice.length ⟨0, (s : ℤ), 1⟩ n = s)] (hs : s ≤ n)
    (X : α ^ (n × d)) (j : Fin s) : (X[:s] : α ^ (s × d))[j] = X[j.castLE hs] := by
    have he : Slice.length ⟨0, (s : ℤ), 1⟩ n = s := Fact.out
    refine (GetCast.eq.Get.of.Eq.fun he X[:s] j).trans ?_
    refine (GetGet_Slice0.eq.Get.fun (b := s) X (j.cast he.symm)).trans ?_
    exact congrArg X (Fin.ext rfl)
  have hrow {s : ℕ} [Fact (Slice.length ⟨0, (s : ℤ), 1⟩ n = s)] (hs : s ≤ n) (j : Fin s) :
    (A ⟨s, Nat.lt_succ_of_le hs⟩ / ((A ⟨s, Nat.lt_succ_of_le hs⟩).sum₁ : Fin 1 → Fin s → α)ᵀ * (V[:s] : α ^ (s × p)))[j] =
      (Q[j.castLE hs] ᵥ* (∑ t ∈ Iic (j.castLE hs), K[t] ᵥ*ᵥ V[t])) / (Q[j.castLE hs] ⬝ᵥ (∑ t ∈ Iic (j.castLE hs), K[t])) := by
    let X : α ^ (s × r) := Q[:s]
    let Y : α ^ (s × r) := K[:s]
    let W : α ^ (s × p) := V[:s]
    refine (congrFun (MulDiv_TSum₁.eq.Stack_DivSumS (fun q x => q ⬝ᵥ x) X Y W) j).trans ?_
    funext b
    rw [Matrix.of_apply]
    have hsum {M : Type _} [AddCommMonoid M] (f : Fin n → M) :
      (∑ t ∈ Iic j, f (t.castLE hs)) = ∑ t ∈ Iic (j.castLE hs), f t := by
      apply sum_bij (fun t _ => t.castLE hs)
      · simp only [mem_Iic, Fin.le_def, Fin.val_castLE, imp_self, implies_true]
      · exact fun _ _ _ _ he => Fin.ext (congrArg (@Fin.val n) he)
      ·
        intro t ht
        have ht := mem_Iic.mp ht
        change t.val ≤ j.val at ht
        exact ⟨⟨t.val, by omega⟩, mem_Iic.mpr ht, rfl⟩
      ·
        intros
        rfl
    erw [← hsum (fun t => K[t]), ← hsum (fun t => K[t] ᵥ*ᵥ V[t])]
    simp only [X, Y, W, hget hs, vecMul_sum, dotProduct_sum, ← vecMul_vecMulVec]
    rfl
  have hn := hrow (le_refl n) i
  have hv : (V[:n] : α ^ (n × p)) = V := by
    funext j
    exact hget (le_refl n) V j
  rw [hv] at hn
  refine hn.trans ?_
  if h : i < k then
    funext j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply, dite_eq_left (Fin.lt_def.mp h)]
    exact congrFun (hrow k.isLt.le ⟨i.val, h⟩).symm j
  else
    have hsplit {M : Type _} [AddCommMonoid M] (f : (Fin r → α) → (Fin p → α) → M) :
      (∑ j ∈ Iic i, f K[j] V[j]) =
        (∑ j, f (K[:k] j) (V[:k] j)) + ∑ j, f (K[k:(i : ℕ) + 1] j) (V[k:(i : ℕ) + 1] j) := by
      refine (SumIic.eq.AddSumIio_SumIcc.of.Le (le_of_not_gt h) (fun j => f K[j] V[j])).trans ?_
      exact congrArg₂ (· + ·)
        (hslice f 0 k (Iio k) (by intro j; rw [mem_Iio]; omega)).symm
        (hslice f k (i.val + 1) (Icc k i) (by intro j; rw [mem_Icc]; omega)).symm
    refine Eq.trans (b := F i) ?_ ?_
    swap
    ·
      funext j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply, dite_eq_right (mt Fin.lt_def.mpr h)]
      exact congrArg (fun t => F t j) (show i = (⟨k.val + (i.val - k.val), by omega⟩ : Fin n) from Fin.ext (by simp only; omega))
    unfold F S Z
    erw [hsplit (fun x _ => x), hsplit vecMulVec]
    simp only [Function.sum, finsum_eq_sum_of_fintype]
    erw [Sum_VecMulVecGetS.eq.MulT (Matrix.of K[:k]) (Matrix.of V[:k]),
      Sum_VecMulVecGetS.eq.MulT (Matrix.of K[k:(i : ℕ) + 1]) (Matrix.of V[k:(i : ℕ) + 1])]
    rfl


-- created on 2026-12-25
-- updated on 2026-12-27
