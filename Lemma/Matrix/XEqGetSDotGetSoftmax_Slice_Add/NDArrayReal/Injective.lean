import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyDiv_TSum₁.All_Any_Get
import Lemma.Hyperreal.XEqMulS.of.XEq.Imp_XEqInvS
import Lemma.Hyperreal.XEqSumS.of.All_XEq.OrAll_NotInfinite
import Lemma.Hyperreal.XEq.of.Eq
import Instance.Coe.FunctionFin.FunctionFin
import Instance.Coe.FunctionFin_Function.Matrix_Fin
import Instance.Coe.Tensor.Function_Matrix_Fin
import Structure.Data.Tensor.Defs
import Instance.Coe.Tensor_PermuteCons_Cons.Tensor_Cons_Cons
import Instance.Coe.Tensor_PermuteCons_Cons_Cons.Tensor_Cons_Cons_Cons
import Instance.Dot.Function_Matrix_Fin.Function_Matrix_Fin.Function_Matrix_Fin
import Def.Data.Tensor.Tensor
import Instance.GetElem.Tensor_Cons.Fin.Tensor.Fun_True
import Instance.HAdd.Matrix_Fin.Function_Matrix_Fin.Function_Matrix_Fin
import Instance.SMul.Function.Matrix
import Instance.Transpose.Function_Matrix_Fin.Function_Matrix_Fin
import Instance.Transpose.Matrix.Matrix
import Notation.Transpose
import Syntax.Data.Tensor.Stack
import Syntax.Data.Tensor.Notation
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.Term.Pow_List
open Matrix Hyperreal
open Vector (GetCast.eq.Get.of.Eq.fun)
open scoped Matrix Transpose
set_option maxHeartbeats 400000


private def flatIndex {a b : ℕ} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  have h : i.val * b + j.val < a * b := by
    have := Nat.mul_le_mul i.isLt (Nat.le_refl b)
    rw [Nat.succ_mul] at this
    omega
  ⟨i.val * b + j.val, h⟩


/-- Indexing a stack along its first axis recovers the corresponding array. -/
@[path]
private lemma get_stack {a : ℕ} {s : List ℕ}
-- given
  (f : Fin a → NDArray ℝ s) (i : Fin a) :
-- imply
  (NDArray.Stack a f)[i] = f[i] := by
-- proof
  apply ndarray_data_injective
  funext j
  have hj : j.val < s.prod := j.isLt
  simp [GetElem.getElem, NDArray.get, NDArray.Stack, Nat.mul_comm i.val, Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]

/--
Gathering columns and permuting the axes gives the same entries in both layouts.
The key layout places the gathered index last, and the value layout places it second.
-/
@[path]
private lemma gather_entries {m n r : ℕ}
-- given
  (X : NDArray ℝ [n, n, r]) (d : Fin m → Fin n)
  (i : Fin n) (j : Fin m) (k : Fin r) :
-- imply
  let Y := [j : m] X[:, d[j]]
  (Y.permute 0 2 : Fin n → ℝ ^ [r, m]) i k j = (X : Fin n → ℝ ^ [n, r]) i d[j] k ∧
    (Y.permute 0 1 : Fin n → ℝ ^ [m, r]) i j k = (X : Fin n → ℝ ^ [n, r]) i d[j] k := by
-- proof
  intro Y
  have hy : Y[j][i][k].item = (X : Fin n → ℝ ^ [n, r]) i d[j] k := by
    unfold Y
    erw [get_stack, get_stack]
    rfl
  constructor
  all_goals
    first
    | change (Y.permuteHead 3).data (flatIndex i (flatIndex k (flatIndex j (0 : Fin 1)))) = _
    | change (Y.permuteHead 2).data (flatIndex i (flatIndex j (flatIndex k (0 : Fin 1)))) = _
    simp [NDArray.permuteHead, NDArray.rotate, flatIndex]
    erw [GetCast.eq.Get.of.Eq.fun]
    simp only [Function.flatten]
    erw [GetCast.eq.Get.of.Eq.fun, GetCast.eq.Get.of.Eq.fun]
    simp [Function.flatten, Function.transpose, Function.splitAt, List.drop]
    refine Eq.trans ?_ hy
    apply congrArg Y.data
    apply Fin.ext
    first
    | change (i.val * (r * m) + (k.val * m + j.val)) / 1 / (m * 1) + n * r * ((i.val * (r * m) + (k.val * m + j.val)) / 1 % (m * 1)) = j.val * (n * (r * 1)) + (i.val * (r * 1) + (k.val * 1 + 0))
    | change (i.val * (m * r) + (j.val * r + k.val)) % (r * 1) + r * ((i.val * (m * r) + (j.val * r + k.val)) / (r * 1) / (m * 1) + n * ((i.val * (m * r) + (j.val * r + k.val)) / (r * 1) % (m * 1))) = j.val * (n * (r * 1)) + (i.val * (r * 1) + (k.val * 1 + 0))
  all_goals try solve | simp [List.drop, Nat.mul_comm, Nat.mul_left_comm]
  ·
    simp only [Nat.div_one, Nat.mul_one]
    rw [← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ m, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.mul_add_mod, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
    ring
  ·
    simp only [Nat.mul_one]
    rw [← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ r, Nat.mul_add_div (Nat.zero_lt_of_lt k.isLt), Nat.mul_add_mod, Nat.div_eq_of_lt k.isLt, Nat.mod_eq_of_lt k.isLt, Nat.add_zero, Nat.mul_comm _ m, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.mul_add_mod, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
    ring

private lemma gather_row
  [NeZero (m : ℕ)]
  {n : ℕ}
  {d : Fin m → Fin n}
-- given
  (h : d.Injective)
  (A : ℝ ^ [n, n])
  (i : Fin n)
  (v : Fin n → ℝ) :
-- imply
  let Ξ : Bool ^ [n, n] := [_ < n] [j < n] decide (j ∈ Finset.univ.image d)
  let S := ((A : ℝ* ^ [n, n]) + ((Ξ : ℝ* ^ [n, n]) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax
  ∑ j : Fin n, S[i][j] * (v[j] : ℝ*) ≈ ↑(∑ j : Fin m, (A[i] ∘ d).softmax j * v[d[j]]) := by
-- proof
  intro Ξ S
  let E : ℝ ^ [n, n] := A.exp ⊙ Ξ
  have hΞ (r : Fin n) : ∃ j : Fin n, Ξ[r][j] := by
    exact ⟨d[(0 : Fin m)], by simp [Ξ, GetElem.getElem]⟩
  have hS (j : Fin n) : S[i][j] ≈ ↑(E[i][j] / E[i].sum) :=
    XEqSoftmaxAdd_Mul_InftyDiv_TSum₁.All_Any_Get (Ξ := Ξ) A hΞ i j
  have hE (j : Fin n) : E[i][j] = if j ∈ Finset.univ.image d then A[i][j].exp else 0 := by
    simp only [GetElem.getElem, E, Ξ, Matrix.hadamard_apply, Matrix.of_apply, Matrix.exp, Exp.exp]
    split <;> rename_i hj <;> simp only [hj, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero]
  simp only [GetElem.getElem] at hE
  have hsum : E[i].sum = (Exp.exp (A[i] ∘ d)).sum := by
    simp only [GetElem.getElem, Function.sum, finsum_eq_sum_of_fintype, hE, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_image h.injOn
  have hmul (j : Fin n) : S[i][j] * (v[j] : ℝ*) ≈ ↑(E[i][j] / E[i].sum * v[j]) :=
    XEqMulS.of.XEq.Imp_XEqInvS (hS j) (fun h => absurd h (NotInfinite v[j]))
  refine (XEqSumS.of.All_XEq.OrAll_NotInfinite (Or.inl fun j : Fin n => NotInfinite (E[i][j] / E[i].sum * v[j])) hmul).trans (XEq.of.Eq ?_)
  refine (map_sum Hyperreal.coeRingHom.toRingHom (fun j : Fin n => E[i][j] / E[i].sum * v[j]) Finset.univ).symm.trans ?_
  simp only [GetElem.getElem] at hsum
  simp only [GetElem.getElem, hsum, hE, ite_div, zero_div, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  apply congrArg Hyperreal.coeRingHom.toRingHom
  exact Finset.sum_image h.injOn

/--
Relative attention over a nonempty list of distinct positions agrees up to infinitesimals
with attention masked to those positions. Each query gathers its own relative keys and
values in the same order as the shared keys and values. Scaling is absorbed into Q.

`Injective` = **单射**
-/
@[path]
private lemma main
  [NeZero (m : ℕ)]
  {n d_z : ℕ}
  {d : Fin m → Fin n}
-- given
  (h : d.Injective)
  (Q K V : ℝ ^ [n, d_z])
  (K' V' : NDArray ℝ [n, n, d_z]) :
-- imply
  ((((Q[:, _] ⬝ (Kᵀ + (K' : Fin n → ℝ ^ [n, d_z])ᵀ))[:, 0] : ℝ* ^ [n, n]) + (([j < n] Bool.toNat (j ∈ Finset.univ.image d) : Fin n → ℝ*) • (𝟙[n, n] : ℝ* ^ [n, n]) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax[:, _] ⬝ (V + (V' : Fin n → ℝ ^ [n, d_z]) : Fin n → ℝ* ^ [n, d_z]))[:, 0] ≈
    (↑(((Matrix.softmax ((Q[:, _] ⬝ (([j < m] K[d[j]] : ℝ ^ [m, d_z])ᵀ + (([j : m] K'[:, d[j]]).permute 0 2 : Fin n → ℝ ^ [d_z, m])))[:, 0] : ℝ ^ [n, m]))[:, _] ⬝ (([j < m] V[d[j]] : ℝ ^ [m, d_z]) + (([j : m] V'[:, d[j]]).permute 0 1 : Fin n → ℝ ^ [m, d_z])))[:, 0] : ℝ ^ [n, d_z]) : ℝ* ^ [n, d_z]) := by
-- proof
  have hΞ : ([j < n] Bool.toNat (j ∈ Finset.univ.image d) : Fin n → ℝ*) • (𝟙[n, n] : ℝ* ^ [n, n]) =
      ([_ < n] [j < n] Bool.toNat (j ∈ Finset.univ.image d) : ℝ* ^ [n, n]) := by
    ext i j
    simp [Matrix.of_apply]
    exact mul_one _
  have hK : (([j : m] K'[:, d[j]]).permute 0 2 : Fin n → ℝ ^ [d_z, m]) =
    fun i => (Matrix.of fun k j => (K' : Fin n → ℝ ^ [n, d_z]) i d[j] k : ℝ ^ [d_z, m]) := by
    funext i
    ext k j
    exact (gather_entries K' d i j k).1
  have hV : (([j : m] V'[:, d[j]]).permute 0 1 : Fin n → ℝ ^ [m, d_z]) =
    fun i => (Matrix.of fun j k => (V' : Fin n → ℝ ^ [n, d_z]) i d[j] k : ℝ ^ [m, d_z]) := by
    funext i
    ext j k
    exact (gather_entries V' d i j k).2
  rw [hΞ, hK, hV]
  intro i a
  exact gather_row h (Q[:, _] ⬝ (Kᵀ + (K' : Fin n → ℝ ^ [n, d_z])ᵀ))[:, 0] i (fun j => (V + (V' : Fin n → ℝ ^ [n, d_z])[i])[j][a])


-- created on 2022-01-11
-- updated on 2026-12-24
