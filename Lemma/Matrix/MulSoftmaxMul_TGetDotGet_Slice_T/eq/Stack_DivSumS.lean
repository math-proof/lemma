import Lemma.Matrix.EqRotary01
import Lemma.Matrix.EqRotary'01
import Lemma.Matrix.InvRotary.eq.TRotary
import Lemma.Matrix.InvRotary'.eq.TRotary'
import Lemma.Matrix.DotMulSRotary'.eq.Dot_MulRotary'Sub
import Lemma.Matrix.DotMulSRotary.eq.Dot_MulRotarySub
import Lemma.Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1
import Lemma.Matrix.Rotary'Neg.eq.TRotary'
import Lemma.Matrix.RotaryNeg.eq.TRotary
open Fin Matrix Real
open scoped Matrix Transpose
set_option maxHeartbeats 800000


-- Keep the vector dot product distinct from batched tensor multiplication.
local infixl:72 (priority := 2100) " ⬝ᵥ " => dotProduct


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
  ((((Q[:, _] : ℝ ^ (n × 1 × d + d)) ⬝ (Rᵀ : ℝ ^ (n × d + d × d + d)) : Fin n → ℝ ^ (1 × d + d))[:, 0] : ℝ ^ (n × d + d)) * (((K[:, _] : ℝ ^ (n × 1 × d + d)) ⬝ (Rᵀ : ℝ ^ (n × d + d × d + d)) : Fin n → ℝ ^ (1 × d + d))[:, 0] : ℝ ^ (n × d + d))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        (Q[i] ⬝ᵥ R[(j - i : ℤ).natAbs] ^ (j - i : ℤ).sign *ᵥ K[j]).exp • V[j]) /
      ∑ j : Fin n,
        (R[i] *ᵥ Q[i] ⬝ᵥ R[j] *ᵥ K[j]).exp :=
-- proof
  MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1 (τ := τ)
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
  ((((Q[:, _] : ℝ ^ (n × 1 × d + d)) ⬝ (Rᵀ : ℝ ^ (n × d + d × d + d)) : Fin n → ℝ ^ (1 × d + d))[:, 0] : ℝ ^ (n × d + d)) * (((K[:, _] : ℝ ^ (n × 1 × d + d)) ⬝ (Rᵀ : ℝ ^ (n × d + d × d + d)) : Fin n → ℝ ^ (1 × d + d))[:, 0] : ℝ ^ (n × d + d))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        (Q[i] ⬝ᵥ R[(j - i : ℤ).natAbs] ^ (j - i : ℤ).sign *ᵥ K[j]).exp • V[j]) /
      ∑ j : Fin n,
        (R[i] *ᵥ Q[i] ⬝ᵥ R[j] *ᵥ K[j]).exp :=
-- proof
  MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1 (τ := τ)
    EqRotary'01
    (fun φ => (Rotary'Neg.eq.TRotary' φ).trans (InvRotary'.eq.TRotary' φ).symm)
    DotMulSRotary'.eq.Dot_MulRotary'Sub Q K V

/--
2D rotary position encoding. Token `i` sits at row `r[i]` and column `c[i]`, and
`R a b` is the rotary embedding of that grid point.

The score between tokens `i` and `j` depends only on the index gaps. Each gap is
the signed power of `R` at the absolute offset, as in
[the one-dimensional schedule](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS).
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
  let B (i : Fin n) := R[r[i]][«c»[i]]
  ((((Q[:, _] : ℝ ^ (n × 1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))) ⬝ (Bᵀ : ℝ ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))) : Fin n → ℝ ^ (1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»)))[:, 0] : ℝ ^ (n × _)) * (((K[:, _] : ℝ ^ (n × 1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))) ⬝ (Bᵀ : ℝ ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))) : Fin n → ℝ ^ (1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»)))[:, 0] : ℝ ^ (n × _))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs] ^ ((«c»[j] : ℤ) - «c»[i]).sign) *ᵥ K[j]) • V[j]) /
      ∑ j : Fin n, Exp.exp (B[i] *ᵥ Q[i] ⬝ᵥ B[j] *ᵥ K[j]) :=
-- proof
  MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1.rotary2d (r := r) (c := c)
    («τ^{\color{magenta} r}» := «τ^{\color{magenta} r}») («τ^{\color{magenta} c}» := «τ^{\color{magenta} c}»)
    (Q := Q) (K := K) (V := V) (ℛ := Function.rotary)
    EqRotary01
    (fun φ => (RotaryNeg.eq.TRotary φ).trans (InvRotary.eq.TRotary φ).symm)
    DotMulSRotary.eq.Dot_MulRotarySub

/--
Interleaved 2D rotary position encoding, the `Function.rotary'` counterpart of
[the half-split 2D schedule](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS.rotary2d).
Token `i` sits at row `r[i]` and column `c[i]`, and `R a b` is the interleaved rotary
embedding of that grid point, whose planes are adjacent index pairs.

The score between tokens `i` and `j` depends only on the index gaps. Each gap is
the signed power of `R` at the absolute offset, as in
[the one-dimensional interleaved schedule](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS.interleave).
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
  let B (i : Fin n) := R[r[i]][«c»[i]]
  ((((Q[:, _] : ℝ ^ (n × 1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))) ⬝ (Bᵀ : ℝ ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))) : Fin n → ℝ ^ (1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»)))[:, 0] : ℝ ^ (n × _)) * (((K[:, _] : ℝ ^ (n × 1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))) ⬝ (Bᵀ : ℝ ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»))) : Fin n → ℝ ^ (1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}»)))[:, 0] : ℝ ^ (n × _))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ (R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs] ^ ((«c»[j] : ℤ) - «c»[i]).sign) *ᵥ K[j]) • V[j]) /
      ∑ j : Fin n, Exp.exp (B[i] *ᵥ Q[i] ⬝ᵥ B[j] *ᵥ K[j]) :=
-- proof
  MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1.rotary2d (r := r) (c := c)
    («τ^{\color{magenta} r}» := «τ^{\color{magenta} r}») («τ^{\color{magenta} c}» := «τ^{\color{magenta} c}»)
    (Q := Q) (K := K) (V := V) (ℛ := Function.rotary')
    EqRotary'01
    (fun φ => (Rotary'Neg.eq.TRotary' φ).trans (InvRotary'.eq.TRotary' φ).symm)
    DotMulSRotary'.eq.Dot_MulRotary'Sub

/--
3D rotary position encoding. Token `i` sits at `(r[i], «c»[i], z[i])`, and
`R a b c` is the rotary embedding of that grid point.

The score between tokens `i` and `j` depends only on the index gaps. Each gap is
the signed power of `R` at the absolute offset along that axis, as in
[the two-dimensional schedule](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS.rotary2d).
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
  let B (i : Fin n) := R[r[i]][«c»[i]][z[i]]
  ((((Q[:, _] : ℝ ^ (n × 1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))) ⬝ (Bᵀ : ℝ ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))) : Fin n → ℝ ^ (1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»)))[:, 0] : ℝ ^ (n × _)) * (((K[:, _] : ℝ ^ (n × 1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))) ⬝ (Bᵀ : ℝ ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))) : Fin n → ℝ ^ (1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»)))[:, 0] : ℝ ^ (n × _))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((«c»[j] : ℤ) - «c»[i]).sign * ((R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j]) • V[j]) /
      ∑ j : Fin n, Exp.exp (B[i] *ᵥ Q[i] ⬝ᵥ B[j] *ᵥ K[j]) :=
-- proof
  Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1.rotary3d (r := r) (c := c)
    (z := z) («τ^{\color{magenta} r}» := «τ^{\color{magenta} r}») («τ^{\color{magenta} c}» := «τ^{\color{magenta} c}») («τ^{\color{magenta} z}» := «τ^{\color{magenta} z}»)
    (Q := Q) (K := K) (V := V) (ℛ := Function.rotary)
    EqRotary01
    (fun φ => (RotaryNeg.eq.TRotary φ).trans (InvRotary.eq.TRotary φ).symm)
    DotMulSRotary.eq.Dot_MulRotarySub

/--
Interleaved 3D rotary position encoding, the `Function.rotary'` counterpart of
[the half-split 3D schedule](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS.rotary3d).
Token `i` sits at `(r[i], «c»[i], z[i])`, and `R a b c` is the interleaved rotary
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
  let B (i : Fin n) := R[r[i]][«c»[i]][z[i]]
  ((((Q[:, _] : ℝ ^ (n × 1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))) ⬝ (Bᵀ : ℝ ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))) : Fin n → ℝ ^ (1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»)))[:, 0] : ℝ ^ (n × _)) * (((K[:, _] : ℝ ^ (n × 1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))) ⬝ (Bᵀ : ℝ ^ (n × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}») × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»))) : Fin n → ℝ ^ (1 × «d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}» + («d^{\color{magenta} r}» + «d^{\color{magenta} c}» + «d^{\color{magenta} z}»)))[:, 0] : ℝ ^ (n × _))ᵀ).softmax * V =
    [i < n]
      (∑ j : Fin n,
        Exp.exp (Q[i] ⬝ᵥ ((R[((r[j] : ℤ) - r[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt))[0]'(Nat.zero_lt_of_lt i.isLt) ^ ((r[j] : ℤ) - r[i]).sign * (R[0]'(Nat.zero_lt_of_lt j.isLt))[((«c»[j] : ℤ) - «c»[i]).natAbs][0]'(Nat.zero_lt_of_lt i.isLt) ^ ((«c»[j] : ℤ) - «c»[i]).sign * ((R[0]'(Nat.zero_lt_of_lt j.isLt))[0]'(Nat.zero_lt_of_lt i.isLt))[((z[j] : ℤ) - z[i]).natAbs] ^ ((z[j] : ℤ) - z[i]).sign) *ᵥ K[j]) • V[j]) /
      ∑ j : Fin n, Exp.exp (B[i] *ᵥ Q[i] ⬝ᵥ B[j] *ᵥ K[j]) :=
-- proof
  Matrix.MulSoftmaxMul_TStack_MulVecGetS.eq.Stack_DivSumS.All_EqDotS_MulVec.All_Eq_Inv.Eq_1.rotary3d (r := r) (c := c)
    (z := z) («τ^{\color{magenta} r}» := «τ^{\color{magenta} r}») («τ^{\color{magenta} c}» := «τ^{\color{magenta} c}») («τ^{\color{magenta} z}» := «τ^{\color{magenta} z}»)
    (Q := Q) (K := K) (V := V) (ℛ := Function.rotary')
    EqRotary'01
    (fun φ => (Rotary'Neg.eq.TRotary' φ).trans (InvRotary'.eq.TRotary' φ).symm)
    DotMulSRotary'.eq.Dot_MulRotary'Sub


-- created on 2023-06-09
-- updated on 2027-01-01
