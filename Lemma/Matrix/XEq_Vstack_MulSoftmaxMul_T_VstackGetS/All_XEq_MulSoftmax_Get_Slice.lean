import Lemma.Matrix.Eq_Vstack_VecMulSoftmaxVecMul_T_VstackGetS.All_Eq_Stack_VecMulSoftmaxVecMul_T_Get_SliceAdd_1
import Lemma.Matrix.Eq_Vstack_VecMulSoftmaxVecMul_T_VstackGetS.All_Eq_Stack_VecMulSoftmaxVecMul_T_Get_Slice_Add_1
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.Coe.FunctionFin_Function.Matrix_Fin
import Theorem.GetElem.EqGet.Nat.FunctionNat
import Def.Matrix_Fin.MatrixFin_FinAdd.Matrix_Fin
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.LinearAlgebra.Matrix.FunSlice
import Lemma.Matrix.XEq_Stack_VecMulSoftmaxVecMul_T_Get_Slice_Add_1
import Lemma.Vector.GetGetSlice.eq.Get_Add.of.GtSubMin
open Matrix Hyperreal Vector
open scoped Matrix
set_option maxHeartbeats 800000


private lemma score_coe
  {d_z : ℕ}
-- given
  (q k : Fin d_z → ℝ) :
-- imply
  ∑ a : Fin d_z, (q[a] : ℝ*) * (k[a] : ℝ*) =
    ↑(∑ a : Fin d_z, q[a] * k[a]) := by
-- proof
  have hmul (a : Fin d_z) : (q[a] : ℝ*) * (k[a] : ℝ*) = ↑(q[a] * k[a]) :=
    (Hyperreal.coeRingHom.map_mul q[a] k[a]).symm
  simp_rw [hmul]
  exact (map_sum Hyperreal.coeRingHom.toRingHom (fun a => q[a] * k[a]) Finset.univ).symm

private lemma read_coe
  {m d : ℕ}
-- given
  (q : Fin d → ℝ) (K V : ℝ ^ (m × d)) (a : Fin d) :
-- imply
  (↑(((q ᵥ* Kᵀ).softmax ᵥ* V) a) : ℝ*) =
    (((fun b => (q b : ℝ*)) ᵥ* (K : ℝ* ^ (m × d))ᵀ).softmax ᵥ* (V : ℝ* ^ (m × d))) a := by
-- proof
  let x := q ᵥ* Kᵀ
  have hx : (fun b => (q b : ℝ*)) ᵥ* (K : ℝ* ^ (m × d))ᵀ = fun i => (x i : ℝ*) := by
    funext i
    exact score_coe q K[i]
  rw [hx]
  have hs (i : Fin m) : (x.softmax i : ℝ*) = (fun j => (x j : ℝ*)).softmax i := by
    unfold Function.softmax Function.sum
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    change Hyperreal.coeRingHom (Exp.exp (x i) / ∑ j, Exp.exp (x j)) =
      Exp.exp (x i : ℝ*) / ∑ j, Exp.exp (x j : ℝ*)
    rw [map_div₀, map_sum]
    rfl
  change Hyperreal.coeRingHom (∑ i, x.softmax i * V i a) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  exact congrArg (· * (V i a : ℝ*)) (hs i)

private lemma slice_read
  {k d t : ℕ}
-- given
  (q : Fin d → ℝ) (K V : ℕ → Fin d → ℝ) (s : ℕ) (h : t ≤ k) :
-- imply
  (q ᵥ* (Function.getSliceFin (K[:k] : ℝ ^ (k × d)) ⟨s, t, 1⟩ : ℝ ^ (_ × d))ᵀ).softmax ᵥ* (Function.getSliceFin (V[:k] : ℝ ^ (k × d)) ⟨s, t, 1⟩ : ℝ ^ (_ × d)) =
    (q ᵥ* (K[s:t] : ℝ ^ (_ × d))ᵀ).softmax ᵥ* (V[s:t] : ℝ ^ (_ × d)) := by
-- proof
  let rows (X : ℕ → Fin d → ℝ) (m : ℕ) : ℝ ^ (m × d) := [i < m] X[(i : ℕ) + s]
  let u : Slice := ⟨s, t, 1⟩
  have he (X : ℕ → Fin d → ℝ) :
    (Function.getSliceFin (X[:k] : ℝ ^ (k × d)) u : ℝ ^ (_ × d)) = rows X (u.length k) := by
    funext i
    have hi : i.val < t ⊓ k - s := by simpa [u, List.LengthSlice.eq.SubMin] using i.isLt
    have hi' := GetGetSlice.eq.Get_Add.of.GtSubMin.fun hi (X[:k] : ℝ ^ (k × d))
    change Function.getSliceFin (X[:k] : ℝ ^ (k × d)) u i = _
    exact hi'.trans (congrArg X (s.add_comm i.val))
  let read (m : ℕ) := (q ᵥ* (rows K m)ᵀ).softmax ᵥ* rows V m
  rw [he K, he V]
  exact congrArg read ((List.LengthSlice.eq.SubMin t k s).trans (by simp [inf_eq_left.mpr h]))

private lemma masked_rows
  {l k d_z : ℕ}
  {Z : (n : ℕ) → ℝ ^ (n × d_z)}
  {Q K V : ℕ → Fin d_z → ℝ}
-- given
  (h : (Z k : ℝ* ^ (k × d_z)) ≈
      (((Q[:k] : ℝ ^ (k × d_z)) : ℝ* ^ (k × d_z)) * ((K[:k] : ℝ ^ (k × d_z)) : ℝ* ^ (k × d_z))ᵀ + ((𝟙[k, k] : ℝ* ^ (k × k)).tril.triu (-l) - (𝟙[k, k] : ℝ* ^ (k × k))) * ∞).softmax * ((V[:k] : ℝ ^ (k × d_z)) : ℝ* ^ (k × d_z))) :
-- imply
  let lift (X : ℕ → Fin d_z → ℝ) (i : ℕ) (b : Fin d_z) := (X i b : ℝ*)
  let R (k : ℕ) : ℝ* ^ (k × d_z) := [i < k]
    (lift Q i ᵥ* ((lift K)[((i : ℕ) - l : ℕ):(i : ℕ) + 1] : ℝ* ^ (_ × d_z))ᵀ).softmax ᵥ* ((lift V)[((i : ℕ) - l : ℕ):(i : ℕ) + 1] : ℝ* ^ (_ × d_z))
  (Z k : ℝ* ^ (k × d_z)) ≈ R k := by
-- proof
  intro lift R
  let Qk : ℝ ^ (k × d_z) := Q[:k]
  let Kk : ℝ ^ (k × d_z) := K[:k]
  let Vk : ℝ ^ (k × d_z) := V[:k]
  have hm : (Qk : ℝ* ^ (k × d_z)) * (Kk : ℝ* ^ (k × d_z))ᵀ = ↑(Qk * Kkᵀ) := by
    ext i j
    exact score_coe (Qk i) (Kk j)
  have hz := h
  erw [hm] at hz
  intro i a
  refine (hz i a).trans ((XEq_Stack_VecMulSoftmaxVecMul_T_Get_Slice_Add_1 (l := l) Qk Kk Vk i a).trans (XEq.of.Eq ?_))
  have he := slice_read (Qk i) K V (i.val - l) i.isLt
  refine (congrArg (fun v : Fin d_z → ℝ => (v a : ℝ*)) he).trans ?_
  exact read_coe (Qk i) (K[(i.val - l : ℕ):(i.val + 1 : ℕ)] : ℝ ^ (_ × d_z)) (V[(i.val - l : ℕ):(i.val + 1 : ℕ)] : ℝ ^ (_ × d_z)) a

private lemma append_step
  {n d : ℕ}
  {X Y : ℝ* ^ (n × d)}
  {X' Y' : ℝ* ^ (n + 1 × d)}
  {A B : ℝ* ^ (1 × d)}
-- given
  (h₀ : X ≈ Y)
  (h₁ : X' ≈ Y')
  (h₂ : Y' = Y.vstack A)
  (h₃ : A = B) :
-- imply
  X' ≈ X.vstack B := by
-- proof
  rw [h₂, h₃] at h₁
  intro i a
  refine (h₁ i a).trans ?_
  if hi : i.val < n then
    simp only [Matrix.vstack, Matrix.of_apply, dite_eq_left hi]
    exact (h₀ ⟨i, hi⟩ a).symm
  else
    simp only [Matrix.vstack, Matrix.of_apply, dite_eq_right hi]
    exact XEq.of.Eq rfl

/--
Full-context causal attention keeps every past key and value. Appending a token
leaves earlier outputs unchanged and adds one row computed from the new query
and the updated KV cache. The query absorbs the inverse square root scale.
-/
@[path]
private lemma main
  {n d_z : ℕ}
  {Z : (n : ℕ) → ℝ ^ (n × d_z)}
  {Q K V : ℕ → Fin d_z → ℝ}
-- given
  (h : ∀ n,
    (Z n : ℝ* ^ (n × d_z)) ≈
      (((Q[:n] : ℝ ^ (n × d_z)) : ℝ* ^ (n × d_z)) * ((K[:n] : ℝ ^ (n × d_z)) : ℝ* ^ (n × d_z))ᵀ + ((𝟙[n, n] : ℝ* ^ (n × n)).tril - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * ((V[:n] : ℝ ^ (n × d_z)) : ℝ* ^ (n × d_z))) :
-- imply
  (Z (n + 1) : ℝ* ^ (n + 1 × d_z)) ≈
    (Z n : ℝ* ^ (n × d_z)).vstack
      (((Q[n] : ℝ* ^ (1 × d_z)) * (Matrix.vstack
        ((K[:n] : ℝ ^ (n × d_z)) : ℝ* ^ (n × d_z))
        (K[n] : ℝ* ^ (1 × d_z)))ᵀ).softmax * Matrix.vstack
        ((V[:n] : ℝ ^ (n × d_z)) : ℝ* ^ (n × d_z))
        (V[n] : ℝ* ^ (1 × d_z))) := by
-- proof
  let lift (X : ℕ → Fin d_z → ℝ) (i : ℕ) (b : Fin d_z) := (X i b : ℝ*)
  let R (k : ℕ) : ℝ* ^ (k × d_z) := [i < k]
    (lift Q i ᵥ* ((lift K)[:(i : ℕ) + 1] : ℝ* ^ (_ × d_z))ᵀ).softmax ᵥ* ((lift V)[:(i : ℕ) + 1] : ℝ* ^ (_ × d_z))
  have hR (k : ℕ) : (Z k : ℝ* ^ (k × d_z)) ≈ R k := by
    have mask (A : ℝ* ^ (k × k)) : A.triu (-(k : ℤ)) = A := by
      ext i j
      simp [Matrix.triu, Matrix.masked_fill]
      omega
    have hz := masked_rows (l := k) (k := k) (Z := Z) (Q := Q) (K := K) (V := V)
      (by simpa only [mask] using h k)
    intro i a
    refine (hz i a).trans (XEq.of.Eq ?_)
    let row (s : ℕ) := ((lift Q i ᵥ* ((lift K)[s:(i : ℕ) + 1] : ℝ* ^ (_ × d_z))ᵀ).softmax ᵥ* ((lift V)[s:(i : ℕ) + 1] : ℝ* ^ (_ × d_z))) a
    exact congrArg row (Nat.sub_eq_zero_of_le i.isLt.le)
  exact append_step (hR n) (hR (n + 1))
    (Eq_Vstack_VecMulSoftmaxVecMul_T_VstackGetS.All_Eq_Stack_VecMulSoftmaxVecMul_T_Get_SliceAdd_1
      (n := n) (Z := R) (Q := lift Q) (K := lift K) (V := lift V) (fun _ => rfl)) rfl

/--
Sliding-window causal attention retains up to l previous keys and values
and appends the current pair. The query includes the attention scale.
-/
@[path]
private lemma slide_window
  {l n d_z : ℕ}
  {Z : (n : ℕ) → ℝ ^ (n × d_z)}
  {Q K V : ℕ → Fin d_z → ℝ}
-- given
  (h : ∀ n,
    (Z n : ℝ* ^ (n × d_z)) ≈
      (((Q[:n] : ℝ ^ (n × d_z)) : ℝ* ^ (n × d_z)) * ((K[:n] : ℝ ^ (n × d_z)) : ℝ* ^ (n × d_z))ᵀ + ((𝟙[n, n] : ℝ* ^ (n × n)).tril.triu (-l) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * ((V[:n] : ℝ ^ (n × d_z)) : ℝ* ^ (n × d_z))) :
-- imply
  (Z (n + 1) : ℝ* ^ (n + 1 × d_z)) ≈
    (Z n : ℝ* ^ (n × d_z)).vstack
      (((Q[n] : ℝ* ^ (1 × d_z)) * (Matrix.vstack
        ((K[n - l:n] :
              ℝ ^ ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat × d_z)) :
            ℝ* ^ ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat × d_z))
        (K[n] : ℝ* ^ (1 × d_z)))ᵀ).softmax * Matrix.vstack
        ((V[n - l:n] :
              ℝ ^ ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat × d_z)) :
            ℝ* ^ ((n : ℤ).toNat - ((n : ℤ) - (l : ℤ)).toNat × d_z))
        (V[n] : ℝ* ^ (1 × d_z))) := by
-- proof
  let lift (X : ℕ → Fin d_z → ℝ) (i : ℕ) (b : Fin d_z) := (X i b : ℝ*)
  let R (k : ℕ) : ℝ* ^ (k × d_z) := [i < k]
    (lift Q i ᵥ* ((lift K)[((i : ℕ) - l : ℕ):(i : ℕ) + 1] : ℝ* ^ (_ × d_z))ᵀ).softmax ᵥ* ((lift V)[((i : ℕ) - l : ℕ):(i : ℕ) + 1] : ℝ* ^ (_ × d_z))
  have hR (k : ℕ) : (Z k : ℝ* ^ (k × d_z)) ≈ R k := masked_rows (l := l) (Z := Z) (Q := Q) (K := K) (V := V) (k := k) (h k)
  refine append_step (hR n) (hR (n + 1))
    (Eq_Vstack_VecMulSoftmaxVecMul_T_VstackGetS.All_Eq_Stack_VecMulSoftmaxVecMul_T_Get_Slice_Add_1
      (n := n) (l := l) (Z := R) (Q := lift Q) (K := lift K) (V := lift V) (fun _ => rfl)) ?_
  ext i a
  let cache (X : ℕ → Fin d_z → ℝ) (s : ℕ) :=
    ((lift X)[s:n] : ℝ* ^ (_ × d_z)).vstack ((lift X)[n] : Fin 1 → Fin d_z → ℝ*)
  let row (s : ℕ) := ((lift Q n ᵥ* (cache K s)ᵀ).softmax ᵥ* cache V s) a
  change row (n - l) = row ((n : ℤ) - l).toNat
  exact congrArg row (by omega)


-- created on 2024-02-28
-- updated on 2026-12-30
