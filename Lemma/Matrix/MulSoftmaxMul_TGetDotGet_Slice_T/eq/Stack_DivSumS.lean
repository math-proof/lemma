import Syntax.Term.Get_Slice
import Def.ListNat.SimeqSize_FinProd
import Notation.Infixr.Dot
import Instance.Transpose.Function_Matrix_Fin.Function_Matrix_Fin
import Instance.Transpose.Matrix.Matrix
import Notation.Transpose
import Lemma.Matrix.EqRotary01
import Lemma.Matrix.EqRotary'01
import Lemma.Matrix.InvRotary.eq.TRotary
import Lemma.Matrix.InvRotary'.eq.TRotary'
import Lemma.Matrix.DotMulSRotary'.eq.Dot_MulRotary'Sub
import Lemma.Matrix.DotMulSRotary.eq.Dot_MulRotarySub
import Instance.LinearAlgebra.Matrix.SignPow
import Lemma.Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1
import Lemma.Matrix.Rotary'Neg.eq.TRotary'
import Lemma.Matrix.RotaryNeg.eq.TRotary
import Def.Matrix.Matrix
import Instance.Analysis.SpecialFunctions.Exponential
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Theorem.Matrix.EqGet.Type
open Fin Matrix Real
open scoped Matrix Transpose
set_option maxHeartbeats 800000


local instance [Mul α] [AddCommMonoid α] {n m k p : ℕ} :
  Dot (NDArray α [n, m, k]) (Fin n → α ^ (k × p)) (Fin n → α ^ (m × p)) where
  dot X Y i := (Matrix.of fun j a => X.data (List.equivFin [n, m, k] ⟨i, j, a, PUnit.unit⟩)) * Y[i]

private lemma rotate_rows
  {n m : ℕ}
-- given
  (R : Fin n → ℝ ^ (m × m)) (Q : ℝ ^ (n × m)) :
-- imply
  ((Q[:, _] ⬝ Rᵀ)[:, 0] : ℝ ^ (n × m)) = [i < n] (R[i] *ᵥ Q[i]) := by
-- proof
  ext i j
  change (∑ k : Fin m, Q[:, _].data (List.equivFin [n, 1, m] ⟨i, 0, k, PUnit.unit⟩) * R i j k) = ∑ k, R i j k * Q i k
  refine Finset.sum_congr rfl fun k _ => ?_
  let t := finProdFinEquiv (k, (List.equivFin []) PUnit.unit)
  let s := finProdFinEquiv ((0 : Fin 1), t)
  let x := finProdFinEquiv (i, s)
  rw [mul_comm]
  change R i j k * Q (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2).1 = _
  simp only [x, s, t, Equiv.symm_apply_apply]

/--
Rotary attention collapses to relative angles when each frequency row is linear in the token index.

The usual schedule is `θ[i][j] = λ * i / b ^ (j / d)`. Here that is weakened to `θ[i][j] = τ j * i`.
`Function.rotary` is the half-split rotation, with planes `(j, j + d)`.

The identity is stated without the `1 / √(2 * d)` temperature: in real application, `Q` is passed as
`Q / √(2 * d)`, so the scaling is absorbed into the query.
-/
@[path]
private lemma main
  {n d : ℕ}
  {τ : Fin d → ℝ}
-- given
  (Q K V : ℝ ^ (n × d + d)) :
-- imply
  let R (i : Fin n) := ((i : ℝ) • τ).rotary
  (((Q[:, _] ⬝ Rᵀ)[:, 0] : ℝ ^ (n × d + d)) * ((K[:, _] ⬝ Rᵀ)[:, 0] : ℝ ^ (n × d + d))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        (Q[i] ⬝ᵥ R[(j - i : ℤ).natAbs] ^ (j - i : ℤ).sign *ᵥ K[j]).exp • V[j]) /
      ∑ j : Fin n,
        (R[i] *ᵥ Q[i] ⬝ᵥ R[j] *ᵥ K[j]).exp := by
-- proof
  intro R
  rw [rotate_rows R Q, rotate_rows R K]
  exact MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1 (τ := τ)
    EqRotary01
    (fun φ => (RotaryNeg.eq.TRotary φ).trans (InvRotary.eq.TRotary φ).symm)
    DotMulSRotary.eq.Dot_MulRotarySub Q K V

/--
Adjacent-pair form of the same identity. `Function.rotary'` rotates planes `(2j, 2j + 1)`.

As in `main`, the identity carries no `1 / √(2 * d)` temperature: in real application, `Q` is
passed as `Q / √(2 * d)`.
-/
@[path]
private lemma interleave
  {n d : ℕ}
  {τ : Fin d → ℝ}
-- given
  (Q K V : ℝ ^ (n × d + d)) :
-- imply
  let R (i : Fin n) := ((i : ℝ) • τ).rotary'
  (((Q[:, _] ⬝ Rᵀ)[:, 0] : ℝ ^ (n × d + d)) * ((K[:, _] ⬝ Rᵀ)[:, 0] : ℝ ^ (n × d + d))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        (Q[i] ⬝ᵥ R[(j - i : ℤ).natAbs] ^ (j - i : ℤ).sign *ᵥ K[j]).exp • V[j]) /
      ∑ j : Fin n,
        (R[i] *ᵥ Q[i] ⬝ᵥ R[j] *ᵥ K[j]).exp := by
-- proof
  intro R
  rw [rotate_rows R Q, rotate_rows R K]
  exact MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1 (τ := τ)
    EqRotary'01
    (fun φ => (Rotary'Neg.eq.TRotary' φ).trans (InvRotary'.eq.TRotary' φ).symm)
    DotMulSRotary'.eq.Dot_MulRotary'Sub Q K V

/--
2D rotary position encoding. Token `i` sits at row `r[i]` and column `c[i]`, and
`R a b` is the rotary embedding of that grid point.

The score between tokens `i` and `j` depends only on the index gaps. Each gap is
the signed power of `R` at the absolute offset, as in
[the one-dimensional schedule](?lemma=Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS).
When both gaps are nonnegative this is
[the grid rotation at the difference](?lemma=Matrix.MulT_Get.eq.Get_Sub.Ge.Ge).
The temperature \( 1/\sqrt{d} \) is absorbed into \( Q \) (pass \( Q/\sqrt{d} \)).
-/
@[path]
private lemma rotary2d
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → ℝ}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → ℝ}
  {r c : Fin n → Fin n}
  {Q K V : ℝ ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))} :
-- imply
  let R (a b : Fin n) :=
    ((a : ℝ) • «τ^{\color{magenta} r}» ++ (b : ℝ) • «τ^{\color{magenta} c}»).rotary
  let B (i : Fin n) := R[r[i]][c[i]]
  (((Q[:, _] ⬝ Bᵀ)[:, 0] : ℝ ^ (n × _)) * ((K[:, _] ⬝ Bᵀ)[:, 0] : ℝ ^ (n × _))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign
          * (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs] ^ ((c[j] : ℤ) - c[i]).sign) *ᵥ K[j]) • V[j]) /
      ∑ j : Fin n, Exp.exp (B[i] *ᵥ Q[i] ⬝ᵥ B[j] *ᵥ K[j]) := by
-- proof
  intro R B
  rw [rotate_rows B Q, rotate_rows B K]
  exact MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1.rotary2d (r := r) (c := c)
    («τ^{\color{magenta} r}» := «τ^{\color{magenta} r}») («τ^{\color{magenta} c}» := «τ^{\color{magenta} c}»)
    (Q := Q) (K := K) (V := V) (ℛ := Function.rotary)
    EqRotary01
    (fun φ => (RotaryNeg.eq.TRotary φ).trans (InvRotary.eq.TRotary φ).symm)
    DotMulSRotary.eq.Dot_MulRotarySub

/--
Interleaved 2D rotary position encoding, the `Function.rotary'` counterpart of
[the half-split 2D schedule](?lemma=Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS).
Token `i` sits at row `r[i]` and column `c[i]`, and `R a b` is the interleaved rotary
embedding of that grid point, whose planes are adjacent index pairs.

The score between tokens `i` and `j` depends only on the index gaps. Each gap is
the signed power of `R` at the absolute offset, as in
[the one-dimensional interleaved schedule](?lemma=Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS).
The temperature \( 1/\sqrt{d} \) is absorbed into \( Q \) (pass \( Q/\sqrt{d} \)).
-/
@[path]
private lemma rotary'2d
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → ℝ}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → ℝ}
  {r c : Fin n → Fin n}
  {Q K V : ℝ ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))} :
-- imply
  let R (a b : Fin n) :=
    ((a : ℝ) • «τ^{\color{magenta} r}» ++ (b : ℝ) • «τ^{\color{magenta} c}»).rotary'
  let B (i : Fin n) := R[r[i]][c[i]]
  (((Q[:, _] ⬝ Bᵀ)[:, 0] : ℝ ^ (n × _)) * ((K[:, _] ⬝ Bᵀ)[:, 0] : ℝ ^ (n × _))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign
          * (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs] ^ ((c[j] : ℤ) - c[i]).sign) *ᵥ K[j]) • V[j]) /
      ∑ j : Fin n, Exp.exp (B[i] *ᵥ Q[i] ⬝ᵥ B[j] *ᵥ K[j]) := by
-- proof
  intro R B
  rw [rotate_rows B Q, rotate_rows B K]
  exact MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1.rotary2d (r := r) (c := c)
    («τ^{\color{magenta} r}» := «τ^{\color{magenta} r}») («τ^{\color{magenta} c}» := «τ^{\color{magenta} c}»)
    (Q := Q) (K := K) (V := V) (ℛ := Function.rotary')
    EqRotary'01
    (fun φ => (Rotary'Neg.eq.TRotary' φ).trans (InvRotary'.eq.TRotary' φ).symm)
    DotMulSRotary'.eq.Dot_MulRotary'Sub

/--
3D rotary position encoding. Token `i` sits at `(r[i], c[i], z[i])`, and
`R a b c` is the rotary embedding of that grid point.

The score between tokens `i` and `j` depends only on the index gaps. Each gap is
the signed power of `R` at the absolute offset along that axis, as in
[the two-dimensional schedule](?lemma=Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.rotary2d).
When all three gaps are nonnegative this is
[the grid rotation at the difference](?lemma=Matrix.MulT_Get.eq.Get_Sub.Ge.Ge.Ge).
The temperature \( 1/\sqrt{d} \) is absorbed into \( Q \) (pass \( Q/\sqrt{d} \)).
-/
@[path]
private lemma rotary3d
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» «d^{\color{magenta} z}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → ℝ}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → ℝ}
  {«τ^{\color{magenta} z}» : Fin «d^{\color{magenta} z}» → ℝ}
  {r c z : Fin n → Fin n}
  {Q K V : ℝ ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))} :
-- imply
  let R (a b c : Fin n) :=
    ((a : ℝ) • «τ^{\color{magenta} r}» ++ (b : ℝ) • «τ^{\color{magenta} c}» ++ (c : ℝ) • «τ^{\color{magenta} z}»).rotary
  let B (i : Fin n) := R[r[i]][c[i]][z[i]]
  (((Q[:, _] ⬝ Bᵀ)[:, 0] : ℝ ^ (n × _)) * ((K[:, _] ⬝ Bᵀ)[:, 0] : ℝ ^ (n × _))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign
          * (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((c[j] : ℤ) - c[i]).sign
          * ((R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j]) • V[j]) /
      ∑ j : Fin n, Exp.exp (B[i] *ᵥ Q[i] ⬝ᵥ B[j] *ᵥ K[j]) := by
-- proof
  intro R B
  rw [rotate_rows B Q, rotate_rows B K]
  exact Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1.rotary3d (r := r) (c := c)
    (z := z) («τ^{\color{magenta} r}» := «τ^{\color{magenta} r}») («τ^{\color{magenta} c}» := «τ^{\color{magenta} c}») («τ^{\color{magenta} z}» := «τ^{\color{magenta} z}»)
    (Q := Q) (K := K) (V := V) (ℛ := Function.rotary)
    EqRotary01
    (fun φ => (RotaryNeg.eq.TRotary φ).trans (InvRotary.eq.TRotary φ).symm)
    DotMulSRotary.eq.Dot_MulRotarySub

/--
Interleaved 3D rotary position encoding, the `Function.rotary'` counterpart of
[the half-split 3D schedule](?lemma=Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.rotary3d).
Token `i` sits at `(r[i], c[i], z[i])`, and `R a b c` is the interleaved rotary
embedding of that grid point, whose planes are adjacent index pairs.

The score between tokens `i` and `j` depends only on the index gaps. Each gap is
the signed power of `R` at the absolute offset along that axis.
The temperature \( 1/\sqrt{d} \) is absorbed into \( Q \) (pass \( Q/\sqrt{d} \)).
-/
@[path]
private lemma rotary'3d
  {n «d^{\color{magenta} r}» «d^{\color{magenta} c}» «d^{\color{magenta} z}» : ℕ}
  {«τ^{\color{magenta} r}» : Fin «d^{\color{magenta} r}» → ℝ}
  {«τ^{\color{magenta} c}» : Fin «d^{\color{magenta} c}» → ℝ}
  {«τ^{\color{magenta} z}» : Fin «d^{\color{magenta} z}» → ℝ}
  {r c z : Fin n → Fin n}
  {Q K V : ℝ ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))} :
-- imply
  let R (a b c : Fin n) :=
    ((a : ℝ) • «τ^{\color{magenta} r}» ++ (b : ℝ) • «τ^{\color{magenta} c}» ++ (c : ℝ) • «τ^{\color{magenta} z}»).rotary'
  let B (i : Fin n) := R[r[i]][c[i]][z[i]]
  (((Q[:, _] ⬝ Bᵀ)[:, 0] : ℝ ^ (n × _)) * ((K[:, _] ⬝ Bᵀ)[:, 0] : ℝ ^ (n × _))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign
          * (R[0]'(Nat.zero_lt_of_lt j.isLt))[((c[j] : ℤ) - c[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((c[j] : ℤ) - c[i]).sign
          * ((R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j]) • V[j]) /
      ∑ j : Fin n, Exp.exp (B[i] *ᵥ Q[i] ⬝ᵥ B[j] *ᵥ K[j]) := by
-- proof
  intro R B
  rw [rotate_rows B Q, rotate_rows B K]
  exact Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1.rotary3d (r := r) (c := c)
    (z := z) («τ^{\color{magenta} r}» := «τ^{\color{magenta} r}») («τ^{\color{magenta} c}» := «τ^{\color{magenta} c}») («τ^{\color{magenta} z}» := «τ^{\color{magenta} z}»)
    (Q := Q) (K := K) (V := V) (ℛ := Function.rotary')
    EqRotary'01
    (fun φ => (Rotary'Neg.eq.TRotary' φ).trans (InvRotary'.eq.TRotary' φ).symm)
    DotMulSRotary'.eq.Dot_MulRotary'Sub


-- created on 2023-06-09
-- updated on 2026-12-31
