import Lemma.Matrix.BandPart.of.Ge_Sub_1
import Lemma.Matrix.XEqMulSoftmaxAddDivMul_T_Sqrt_MulSub_1Infty_Stack_VecMulSoftmaxDivVecMul_TGet_Slice_Add
import Lemma.Vector.Sum_IteIn_Ico.eq.SumGetSlice
import Theorem.Matrix.EqGet.Type
open Complex Hyperreal Matrix Real Vector
set_option maxHeartbeats 500000


/--
Causal attention written with an explicit normalisation: the banded softmax of `QKᵀ/√d`
applied to `V` is the ratio of the exponential-weighted value sum to the exponential sum
over the causal window `[0, i]`,

\[
\left(\mathrm{softmax}(QK^{\top}/\sqrt d + (\Xi - 1)\infty)\,V\right)_{i}
\approx
\frac{\sum_{j \le i} e^{Q_i\cdot K_j/\sqrt d}\,V_{j}}
{\sum_{j \le i} e^{Q_i\cdot K_j/\sqrt d}}.
\]
-/
@[path]
private lemma main
  [NeZero (n : ℕ)]
  {d_z : ℕ}
-- given
  (Q K V : ℝ ^ [n, d_z]) :
-- imply
  (((Q * Kᵀ / √(d_z : ℝ) : ℝ* ^ [n, n]) +
      ((𝟙[n, n] : ℝ* ^ [n, n]).band_part n 0 - 1) * ∞).softmax *
      (V : ℝ* ^ [n, d_z])) ≈
    ↑([i < n]
      (∑ j ∈ Finset.Icc (0 : Fin n) i,
          (Q[i] ⬝ᵥ K[j] / √(d_z : ℝ)).exp • V[j]) /
        (∑ j ∈ Finset.Icc (0 : Fin n) i,
          (Q[i] ⬝ᵥ K[j] / √(d_z : ℝ)).exp)) := by
-- proof
  intro i a
  have hone:
    (𝟙[n, n] : ℝ* ^ [n, n]) = Matrix.of (fun (_ : Fin n) (_ : Fin n) => (1 : ℝ*)) := by
    simp
  have hband:
    (𝟙[n, n] : ℝ* ^ [n, n]).band_part n 0 =
      (𝟙[n, n] : ℝ* ^ [n, n]).band_part (n - 1) 0 := by
    rw [hone, BandPart.of.Ge_Sub_1 (Nat.sub_le n 1)]
  have h :=
    XEqMulSoftmaxAddDivMul_T_Sqrt_MulSub_1Infty_Stack_VecMulSoftmaxDivVecMul_TGet_Slice_Add (l := n - 1) Q K V
  simp only [hband]
  set Eexp : ℝ ^ [n, n] := (Q * Kᵀ / √(d_z : ℝ)).exp
  have hvec:
    Function.exp (Q[i] ᵥ* K[(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)]ᵀ / √(d_z : ℝ)) =
      Eexp[i][(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)] := rfl
  have hia := h i a
  simp only [Matrix.of_apply] at hia
  let x := Q[i] ᵥ* K[(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)]ᵀ / √(d_z : ℝ)
  let Vs := V[(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)]
  have hsoft : (x.softmax ᵥ* Vs) a = (x.exp ᵥ* Vs / x.exp.sum) a := by
    unfold Function.softmax
    simp only [Function.exp, Matrix.vecMul, dotProduct, Function.sum,
      finsum_eq_sum_of_fintype]
    change (∑ j, (Exp.exp (x j) / (∑ j, Exp.exp (x j))) * Vs j a) =
      ((∑ j, Exp.exp (x j) * Vs j a) / (∑ j, Exp.exp (x j)))
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact div_mul_eq_mul_div₀ (Exp.exp (x j)) (Vs j a) (∑ j, Exp.exp (x j))
  rw [show (Q[i] ᵥ* K[(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)]ᵀ / √(d_z : ℝ)) = x from rfl,
    show V[(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)] = Vs from rfl] at hia
  rw [hsoft] at hia
  dsimp only [x, Vs] at hia
  rw [hvec] at hia
  refine hia.trans (XEq.of.Eq ?_)
  have hwin (j : Fin n):
    (i : ℕ) - (n - 1) ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + 1 ↔
      (j : ℤ) - (i : ℤ) ≤ 0 := by
    have hi : (i : ℕ) < n := i.isLt
    have hn : 0 < n := NeZero.pos n
    constructor <;> intro hq <;> omega
  have hrow:
    (Eexp[i][(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)] ᵥ*
        Function.getSliceFin V
                    ⟨((i - (n - 1) : ℕ) : ℤ), (((i : ℕ) + 1 : ℕ) : ℤ), 1⟩ /
      Eexp[i][(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)].sum) a =
      Eexp[i][(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)] ⬝ᵥ
      (Vᵀ a)[(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)] /
      Eexp[i][(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)].sum := rfl
  rw [hrow]
  have hdot:
    Eexp[i][(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)] ⬝ᵥ
      (Vᵀ a)[(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)] =
      (fun k : Fin n => Eexp[i][k] * V k a)[(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)].sum := by
    simp only [dotProduct, Function.sum, finsum_eq_sum_of_fintype, Function.getSliceFin,
      Matrix.getElem_apply, Matrix.transpose_apply, GetElem.fin]
  have hset:
    Finset.univ.filter (fun x : Fin n =>
        (x : ℕ) ∈ Set.Ico (i - (n - 1) : ℕ) ((i : ℕ) + 1)) = Finset.Icc 0 i := by
    ext x
    have hi : (i : ℕ) < n := i.isLt
    have hzero : (i : ℕ) - (n - 1) = 0 := by omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Set.mem_Ico,
      Fin.le_def, Fin.val_zero, Nat.zero_le, true_and, hzero]
    omega
  have hnum:
    Eexp[i][(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)] ⬝ᵥ
      (Vᵀ a)[(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)] =
      ∑ j ∈ Finset.Icc (0 : Fin n) i,
        V j a * (Q[i] ⬝ᵥ K[j] / √(d_z : ℝ)).exp := by
    rw [hdot, ← Sum_IteIn_Ico.eq.SumGetSlice.fun
      (fun k : Fin n => Eexp[i][k] * V k a) (i - (n - 1) : ℕ) ((i : ℕ) + 1 : ℕ)]
    rw [← Finset.sum_filter, hset]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [GetElem.fin, Matrix.getElem_apply, Eexp, Matrix.exp, Exp.exp,
      Matrix.div_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, _root_.mul_comm]
  have hden:
    Eexp[i][(i - (n - 1) : ℕ):((i : ℕ) + 1 : ℕ)].sum =
      ∑ j ∈ Finset.Icc (0 : Fin n) i,
        (Q[i] ⬝ᵥ K[j] / √(d_z : ℝ)).exp := by
    rw [← Sum_IteIn_Ico.eq.SumGetSlice.fun Eexp[i] (i - (n - 1) : ℕ) ((i : ℕ) + 1 : ℕ)]
    rw [← Finset.sum_filter, hset]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [GetElem.fin, Matrix.getElem_apply, Eexp, Matrix.exp, Exp.exp,
      Matrix.div_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
  rw [hnum, hden]
  simp only [Matrix.of_apply, HDiv.hDiv, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, _root_.mul_comm, Matrix.getElem_apply]


-- created on 2023-06-18
-- updated on 2026-12-08
