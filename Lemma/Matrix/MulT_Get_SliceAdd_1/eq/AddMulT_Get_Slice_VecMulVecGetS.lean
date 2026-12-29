import Instance.CoeDep.FunctionFin_Function.Type.Matrix_Fin
import Lemma.Matrix.Sum_VecMulVecGetS.eq.MulT
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetGet_Slice0.eq.Get
open Matrix List Vector
open scoped Matrix


/--
Extending a key–value prefix by one row adds its outer product to the memory.
This is the state update in equation (15) of
[Linear Attention, part 1](http://myhz0606.com/article/linear_attention_p1).
-/
@[path]
private lemma main
  [AddCommMonoid α]
  [Mul α]
  {n r p : ℕ}
-- given
  (K : α ^ (n × r))
  (V : α ^ (n × p))
  (i : Fin n) :
-- imply
  have : Fact (Slice.length ⟨(0 : ℤ), ((i : ℕ) : ℤ), (1 : ℤ)⟩ n = (i : ℕ)) := by
    refine ⟨?_⟩
    exact (LengthSlice.eq.SubMin (n := (i : ℕ)) (m := n) (j := 0)).trans (by have := i.isLt; omega)
  have : Fact (Slice.length ⟨(0 : ℤ), ((i : ℕ) : ℤ) + 1, (1 : ℤ)⟩ n = (i : ℕ) + 1) := by
    refine ⟨?_⟩
    exact (LengthSlice.eq.SubMin (n := (i : ℕ) + 1) (m := n) (j := 0)).trans (by have := i.isLt; omega)
  (K[:(i : ℕ) + 1] : α ^ ((i : ℕ) + 1 × r))ᵀ * (V[:(i : ℕ) + 1] : α ^ ((i : ℕ) + 1 × p)) =
    (K[:i] : α ^ (i × r))ᵀ * (V[:i] : α ^ (i × p)) + K[i] ᵥ*ᵥ V[i] := by
-- proof
  intros
  have hr₁ {d : ℕ} (X : α ^ (n × d)) (j : Fin (i.val + 1)) :
    (X[:(i : ℕ) + 1] : α ^ (i.val + 1 × d))[j] = X[j.castLE i.isLt] := by
    have he : Slice.length ⟨(0 : ℤ), ((i : ℕ) : ℤ) + 1, (1 : ℤ)⟩ n = i.val + 1 := Fact.out
    refine (GetCast.eq.Get.of.Eq.fun he X[:(i : ℕ) + 1] j).trans ?_
    refine (GetGet_Slice0.eq.Get.fun (b := i.val + 1) X (j.cast he.symm)).trans ?_
    exact congrArg X (Fin.ext rfl)
  have hr {d b : ℕ} (X : α ^ (n × d)) (h : b ≤ n)
    [Fact (Slice.length ⟨(0 : ℤ), (b : ℤ), (1 : ℤ)⟩ n = b)] (j : Fin b) :
    (X[:b] : α ^ (b × d))[j] = X[j.castLE h] := by
    have he : Slice.length ⟨(0 : ℤ), (b : ℤ), (1 : ℤ)⟩ n = b := Fact.out
    refine (GetCast.eq.Get.of.Eq.fun he X[:b] j).trans ?_
    refine (GetGet_Slice0.eq.Get.fun (b := b) X (j.cast he.symm)).trans ?_
    exact congrArg X (Fin.ext rfl)
  rw [← Sum_VecMulVecGetS.eq.MulT, ← Sum_VecMulVecGetS.eq.MulT, Fin.sum_univ_castSucc]
  congr 1
  ·
    apply Finset.sum_congr rfl
    intro j _
    rw [hr K i.isLt.le, hr V i.isLt.le, hr₁ K, hr₁ V]
    rfl
  ·
    rw [hr₁ K, hr₁ V]
    rfl


-- created on 2026-12-25
