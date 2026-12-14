import Def.LinearAlgebra.Matrix.HStack
import Def.LinearAlgebra.Matrix.VStack
import Def.Matrix.Matrix
import Notation.Fun
import Theorem.Matrix.EqSum₁.Type
import Instance.CoeDep.Matrix_Fin.Type.Matrix_Fin
import Instance.CoeDep.FunctionFin_Function.Type.FunctionFin_Function
import Instance.CoeDep.FunctionFin_Function.Type.Matrix_Fin
import Instance.HDiv.Matrix.Matrix.Matrix
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Instance.LinearAlgebra.Matrix.FunSlice
import Mathlib.LinearAlgebra.Matrix.Defs
import Theorem.Matrix.Eq_Div.Type.Type.Type
import Theorem.Matrix.Eq_Mul.Type.Type.Type
import Instance.LinearAlgebra.Matrix.IsClose
import Theorem.Matrix.Eq_Mul.Type.Type.Function
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
import Lemma.Hyperreal.OfRealExp.eq.ExpOfReal
import Lemma.Hyperreal.XEq.of.Eq
import Lemma.Hyperreal.XEqSumS.of.All_XEq.OrAll_NotInfinite
import Lemma.Hyperreal.XEqDivS.of.XEq.XEq.NotInfinitesimal
import Lemma.Hyperreal.XEqExpAdd_NegInfty0
import Lemma.List.LengthSlice.eq.Min
import Lemma.List.LengthSlice.eq.SubMin
import Lemma.Vector.EqGetIndices.of.Lt_Min
import Lemma.Vector.GetGetSlice.eq.Get_Add.of.GtSubMin
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Syntax.LinearAlgebra.Matrix.Ones
import Syntax.LinearAlgebra.Matrix.Pow
import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Instance.Transpose.FunctionFin.FunctionFin_FunctionFin1
import Instance.SMul.FunctionFin_FunctionFin1.Matrix
import Notation.Transpose
open Matrix Vector Hyperreal List
open scoped Matrix Transpose


/--
py: `softmax(Q @ K.T / sqrt(d_z) + (-1 + [[0, 1], [1, 0]] + Identity(n)) * oo) @ V`, where the block matrix has zeros on the
`k × k` and `(n-k) × (n-k)` diagonal blocks and ones elsewhere.
Adding the identity matrix and subtracting the all-ones matrix gives zero on the diagonal
and across blocks, and −1 elsewhere. The Lean statement takes the score matrix `A` as given. In py
\[
A : \mathbb{R}^{[n, n]} := Q K^{\top} / \sqrt{d_z}.
\]
The py definitions
\(D = (\exp(\operatorname{ReducedSum}(Q K)/\sqrt{d_z}) 1_{d_z,n})^{\top}\), i.e. \(D_{ia} = e^{A_{ii}}\),
\(A_h = \exp(Q_{:k} K_{k:}^{\top}/\sqrt{d_z})\), i.e. \(A_h_{ij} = e^{A_{i,k+j}}\),
\(A_l = \exp(Q_{k:} K_{:k}^{\top}/\sqrt{d_z})\), i.e. \(A_l_{ij} = e^{A_{k+i,j}}\), the hyperreal masked softmax satisfies
\[
\operatorname{softmax}(A + (\Xi - 1)\infty) V \approx \begin{bmatrix}
\dfrac{A_h \times V_{k:} + D_{:k} V_{:k}}{\sum A_h + D_{:k}} \\[2mm]
\dfrac{A_l \times V_{:k} + D_{k:} V_{k:}}{\sum A_l + D_{k:}}
\end{bmatrix}.
\]
The py hypothesis `k ∈ Range(1, n)` becomes `k ≤ n` here; the proof does not need `1 ≤ k`.
The boundary `k = n` is included: the mask then reduces to the identity, and both sides equal `V`.
`A_h` is `A[:k, k:].exp` and `A_l` is `A[k:, :k].exp`. The other py slices use the repository's slice notation; `V[k:n]`/`D[k:n]` make the stop `n` explicit.
A slice has row type `Fin (Slice.length s n)`, which is only propositionally equal to `k` (resp. `n - k`).
Each transposed diagonal slice scales the corresponding rows of the value matrix across all \(d_z\) columns.
As in py, the two blocks are stacked with `vstack`. `Matrix.vstack` returns `Fin (k + (n - k))` rows, and `(· : ℝ* ^ [n, n])` casts them to `Fin n` through `CoeDep` once `k + (n - k) = n` is a `Fact`. The denominators `∑A_h`, `∑A_l` are the py `ReducedSum`
row sums `Matrix.sum₁`, broadcast across the `d_z` columns.
-/
@[path]
private lemma main
  {n k d_z : ℕ}
-- given
  (k_n : k ≤ n)
  (A : ℝ ^ [n, n])
  (V : ℝ ^ [n, d_z]) :
-- imply
  have : Fact (k + (n - k) = n) := ⟨Nat.add_sub_of_le k_n⟩
  have : Fact (Slice.length ⟨(k : ℤ), (n : ℤ), 1⟩ n = n - k) :=
    ⟨by simp [LengthSlice.eq.SubMin]⟩
  have : Fact (Slice.length ⟨(0 : ℤ), (k : ℤ), 1⟩ n = k) :=
    ⟨by simp [LengthSlice.eq.Min, Nat.min_eq_left k_n]⟩
  let D := A.diag.exp
  let A_h : ℝ ^ [k, n - k] := A[:k, k:].exp
  let A_l : ℝ ^ [n - k, k] := A[k:, :k].exp
  (((A : ℝ* ^ [n, n]) + ((Matrix.vstack
    (Matrix.hstack (0 : ℝ* ^ [k, k]) (𝟙[k, n - k] : ℝ* ^ [k, n - k]))
    (Matrix.hstack (𝟙[n - k, k] : ℝ* ^ [n - k, k]) (0 : ℝ* ^ [n - k, n - k])) :
    ℝ* ^ [n, n]) + (1 : ℝ* ^ [n, n]) - (𝟙[n, n] : ℝ* ^ [n, n]) : ℝ* ^ [n, n]) * ∞).softmax * (V : ℝ* ^ [n, d_z])) ≈
    ↑(Matrix.vstack
      ((A_h * (V[k:n] : ℝ ^ [n - k, d_z]) + (D[:k] : Fin k → ℝ)ᵀ • (V[:k] : ℝ ^ [k, d_z])) /
      (A_h.sum₁ + (D[:k] : Fin k → ℝ))ᵀ)
      ((A_l * (V[:k] : ℝ ^ [k, d_z]) + (D[k:n] : Fin (n - k) → ℝ)ᵀ • (V[k:n] : ℝ ^ [n - k, d_z])) /
      (A_l.sum₁ + (D[k:n] : Fin (n - k) → ℝ))ᵀ) :
      ℝ ^ [n, d_z]) := by
-- proof
  intro _ _ _ diagExp A_h A_l i a
  let Ξ : ℝ* ^ [n, n] :=
    (Matrix.vstack
      (Matrix.hstack (0 : ℝ* ^ [k, k]) (𝟙[k, n - k] : ℝ* ^ [k, n - k]))
      (Matrix.hstack (𝟙[n - k, k] : ℝ* ^ [n - k, k]) (0 : ℝ* ^ [n - k, n - k])) :
      ℝ* ^ [n, n]) + (1 : ℝ* ^ [n, n])
  let D : ℝ ^ [n, d_z] := (A.diag.exp • (𝟙[d_z, n] : ℝ ^ [d_z, n]))ᵀ
  have : Fact (Slice.length ⟨(k : ℤ), (n : ℤ), 1⟩ n = n - k) :=
    ⟨by simp [LengthSlice.eq.SubMin]⟩
  have : Fact (Slice.length ⟨(0 : ℤ), (k : ℤ), 1⟩ n = k) :=
    ⟨by simp [LengthSlice.eq.Min, Nat.min_eq_left k_n]⟩
  let hl : Slice.length ⟨(0 : ℤ), (k : ℤ), 1⟩ n = k :=
    by simp [LengthSlice.eq.Min, Nat.min_eq_left k_n]
  let ht : Slice.length ⟨(k : ℤ), (n : ℤ), 1⟩ n = n - k :=
    by simp [LengthSlice.eq.SubMin]
  let Vh : ℝ ^ [k, d_z] := Matrix.reindex (finCongr hl) (Equiv.refl (Fin d_z)) (Matrix.of V[:k])
  let Vt : ℝ ^ [n - k, d_z] := (V[k:n] : ℝ ^ [n - k, d_z])
  let Dh : ℝ ^ [k, d_z] := Matrix.reindex (finCongr hl) (Equiv.refl (Fin d_z)) (Matrix.of D[:k])
  let Dt : ℝ ^ [n - k, d_z] := Matrix.reindex (finCongr ht) (Equiv.refl (Fin d_z)) (Matrix.of D[k:n])
  let topOld : ℝ ^ [k, d_z] := (A_h * Vt + Dh ⊙ Vh) / (Dh + (A_h.sum₁ • (𝟙[d_z, k] : ℝ ^ [d_z, k]))ᵀ)
  let botOld : ℝ ^ [n - k, d_z] := (A_l * Vh + Dt ⊙ Vt) / (Dt + (A_l.sum₁ • (𝟙[d_z, n - k] : ℝ ^ [d_z, n - k]))ᵀ)
  have hVh : ∀ (x : Fin k) (a : Fin d_z), Vh x a = V ⟨x, by omega⟩ a := by
    intro x a
    simp only [Vh, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.refl_symm, Equiv.refl_apply]
    rw [show ((finCongr hl).symm x : Fin (Slice.length ⟨(0 : ℤ), (k : ℤ), 1⟩ n)) =
        ⟨(x : ℕ), by simp [LengthSlice.eq.Min, Nat.min_eq_left k_n]⟩
      from Fin.ext (by simp [finCongr_symm, finCongr_apply, Fin.val_cast])]
    refine congrArg (fun g : Fin d_z → ℝ => g[a]) ?_
    refine congrArg V ?_
    apply Fin.ext
    simpa [GetElem.fin] using Vector.EqGetIndices.of.Lt_Min.fun
      (n := k) (m := n) (i := (x : ℕ)) (by simp [Nat.min_eq_left k_n])
  have hVt : ∀ (x : Fin (n - k)) (a : Fin d_z), Vt x a = V ⟨k + x, by omega⟩ a := by
    intro x a
    have hre :
      Vt =
        Matrix.reindex (finCongr ht) (Equiv.refl (Fin d_z))
          (let s : ℝ ^ [_, _] := V[k:n]; s) := by
      unfold Vt
      exact CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq ht
        (let s : ℝ ^ [_, _] := V[k:n]; s)
    simp only [hre]
    exact congrFun (Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
      (m := n) (n := n) (j := k) (i := (x : ℕ)) (by simp) V) a
  have hDh : ∀ (x : Fin k) (a : Fin d_z), Dh x a = D ⟨x, by omega⟩ a := by
    intro x a
    simp only [Dh, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.refl_symm, Equiv.refl_apply]
    rw [show ((finCongr hl).symm x : Fin (Slice.length ⟨(0 : ℤ), (k : ℤ), 1⟩ n)) =
        ⟨(x : ℕ), by simp [LengthSlice.eq.Min, Nat.min_eq_left k_n]⟩
      from Fin.ext (by simp [finCongr_symm, finCongr_apply, Fin.val_cast])]
    refine congrArg (fun g : Fin d_z → ℝ => g[a]) ?_
    refine congrArg D ?_
    apply Fin.ext
    simpa [GetElem.fin] using Vector.EqGetIndices.of.Lt_Min.fun
      (n := k) (m := n) (i := (x : ℕ)) (by simp [Nat.min_eq_left k_n])
  have hDt : ∀ (x : Fin (n - k)) (a : Fin d_z), Dt x a = D ⟨k + x, by omega⟩ a := by
    intro x a
    simp only [Dt, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply]
    exact congrFun (Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
      (m := n) (n := n) (j := k) (i := (x : ℕ)) (by simp) D) a
  have htop (x : Fin k) (a : Fin d_z) :
    ((A_h * (V[k:n] : ℝ ^ [n - k, d_z]) + ((D[:k] : ℝ ^ [k, d_z]) ⊙ (V[:k] : ℝ ^ [k, d_z]) : ℝ ^ [k, d_z])) /
    ((A_h.sum₁ • (𝟙[d_z, k] : ℝ ^ [d_z, k]))ᵀ + (D[:k] : ℝ ^ [k, d_z]))) x a = topOld x a := by
    have hD : (D[:k] : ℝ ^ [k, d_z]) = Dh := by
      unfold Dh
      exact CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hl (Matrix.of D[:k])
    have hV : (V[:k] : ℝ ^ [k, d_z]) = Vh := by
      unfold Vh
      exact CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hl (Matrix.of V[:k])
    have hHad : ((D[:k] : ℝ ^ [k, d_z]) ⊙ (V[:k] : ℝ ^ [k, d_z]) : ℝ ^ [k, d_z]) = Dh ⊙ Vh := by
      ext y b
      simp only [Matrix.hadamard_apply]
      rw [show ((D[:k] : ℝ ^ [k, d_z]) y b) = Dh y b from congrFun (congrFun hD y) b,
        show ((V[:k] : ℝ ^ [k, d_z]) y b) = Vh y b from congrFun (congrFun hV y) b]
    rw [show (V[k:n] : ℝ ^ [n - k, d_z]) = Vt from rfl, hHad, hD]
    rw [_root_.add_comm (A_h.sum₁ • (𝟙[d_z, k] : ℝ ^ [d_z, k]))ᵀ Dh]
  have hbot (x : Fin (n - k)) (a : Fin d_z) :
    ((A_l * (V[:k] : ℝ ^ [k, d_z]) + ((D[k:n] : ℝ ^ [n - k, d_z]) ⊙ (V[k:n] : ℝ ^ [n - k, d_z]) : ℝ ^ [n - k, d_z])) /
    ((A_l.sum₁ • (𝟙[d_z, n - k] : ℝ ^ [d_z, n - k]))ᵀ + (D[k:n] : ℝ ^ [n - k, d_z]))) x a = botOld x a := by
    have hVpre : (V[:k] : ℝ ^ [k, d_z]) = Vh := by
      unfold Vh
      exact CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hl (Matrix.of V[:k])
    have hD : (D[k:n] : ℝ ^ [n - k, d_z]) = Dt := by
      unfold Dt
      exact CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq ht (Matrix.of D[k:n])
    have hV : (V[k:n] : ℝ ^ [n - k, d_z]) = Vt := by
      unfold Vt
      rfl
    have hHad : ((D[k:n] : ℝ ^ [n - k, d_z]) ⊙ (V[k:n] : ℝ ^ [n - k, d_z]) : ℝ ^ [n - k, d_z]) = Dt ⊙ Vt := by
      ext y b
      simp only [Matrix.hadamard_apply]
      rw [show ((D[k:n] : ℝ ^ [n - k, d_z]) y b) = Dt y b from congrFun (congrFun hD y) b,
        show ((V[k:n] : ℝ ^ [n - k, d_z]) y b) = Vt y b from congrFun (congrFun hV y) b]
    rw [hVpre, hHad, hD]
    rw [_root_.add_comm (A_l.sum₁ • (𝟙[d_z, n - k] : ℝ ^ [d_z, n - k]))ᵀ Dt]
  let keep (j : Fin n) : Bool := decide (i = j ∨ ¬((i : ℕ) < k ↔ (j : ℕ) < k))
  let e (j : Fin n) : ℝ := if keep j then Real.exp (A i j) else 0
  let den : ℝ := ∑ j, e j
  let S : ℝ* ^ [n, n] :=
    (A : ℝ* ^ [n, n]) + (Ξ - (𝟙[n, n] : ℝ* ^ [n, n]) : ℝ* ^ [n, n]) * ∞
  let V' : ℝ* ^ [n, d_z] := Matrix.of fun (p : Fin n) (q : Fin d_z) => (V p q : ℝ*)
  have hdiagVec {p q : ℕ} (hp : p = q) (f : Fin p → ℝ) (j : Fin q) :
    (cast (congrArg (fun m => Fin m → ℝ) hp) f) j = f ⟨j, hp ▸ j.isLt⟩ := by
    subst hp
    rfl
  have hDslice :
    ((A.diag.exp[:k] : Fin k → ℝ) • (𝟙[d_z, k] : ℝ ^ [d_z, k]))ᵀ =
      (D[:k] : ℝ ^ [k, d_z]) := by
    ext m c
    have hEq : (D[:k] : ℝ ^ [k, d_z]) = Dh := by
      unfold Dh
      exact CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hl (Matrix.of D[:k])
    rw [hEq, hDh m c]
    simp only [D, Matrix.transpose_apply, Matrix.vec_smul_apply, Matrix.of_apply,
      Matrix.diag_apply, Function.exp, Exp.exp, hdiagVec hl, Function.getSliceFin]
    refine congrArg (fun t : Fin n => Real.exp (A t t) * (↑(1 : ℕ) : ℝ)) ?_
    apply Fin.ext
    simpa [GetElem.fin, LengthSlice.eq.Min, Nat.min_eq_left k_n] using
      Vector.EqGetIndices.of.Lt_Min.fun (n := k) (m := n) (i := (m : ℕ))
        (by simp [Nat.min_eq_left k_n])
  have hDtail :
    ((A.diag.exp[k:n] : Fin (n - k) → ℝ) • (𝟙[d_z, n - k] : ℝ ^ [d_z, n - k]))ᵀ =
      (D[k:n] : ℝ ^ [n - k, d_z]) := by
    ext m c
    have hEq : (D[k:n] : ℝ ^ [n - k, d_z]) = Dt := by
      unfold Dt
      exact CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq ht (Matrix.of D[k:n])
    rw [hEq, hDt m c]
    simp only [D, Matrix.transpose_apply, Matrix.vec_smul_apply, Matrix.of_apply,
      Matrix.diag_apply, Function.exp, Exp.exp, hdiagVec ht]
    have hslice :
      (Function.getSliceFin A.diag.exp ⟨(k : ℤ), (n : ℤ), 1⟩)
        ⟨(m : ℕ), by simp [LengthSlice.eq.SubMin]⟩ =
        A.diag.exp ⟨k + m, by omega⟩ :=
      Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
        (m := n) (n := n) (j := k) (i := (m : ℕ)) (by simp) A.diag.exp
    change (Function.getSliceFin A.diag.exp ⟨(k : ℤ), (n : ℤ), 1⟩)
      ⟨(m : ℕ), by simp [LengthSlice.eq.SubMin]⟩ * (↑(1 : ℕ) : ℝ) = _
    rw [hslice]
    rfl
  have hsmul {p q : ℕ} (v w : Fin q → ℝ) (M : ℝ ^ [p, q]) :
    (v + w) • M = v • M + w • M := by
    ext x y
    simp [Matrix.vec_smul_apply, Matrix.add_apply, Pi.add_apply, add_mul]
  have hscale {m : ℕ} (v : Fin m → ℝ) (M : ℝ ^ [m, d_z]) :
    vᵀ • M = (v • (𝟙[d_z, m] : ℝ ^ [d_z, m]))ᵀ ⊙ M := by
    ext x y
    change v x * M x y = v x * (↑(1 : ℕ) : ℝ) * M x y
    simp
  have hdivCol {m : ℕ} (M : ℝ ^ [m, d_z]) (v : Fin m → ℝ) :
    M / vᵀ = M / (v • (𝟙[d_z, m] : ℝ ^ [d_z, m]))ᵀ := by
    ext x y
    change M x y / v x = M x y / (v x * (↑(1 : ℕ) : ℝ))
    simp
  rw [hscale, hscale, hdivCol, hdivCol,
    hsmul A_h.sum₁ (A.diag.exp[:k] : Fin k → ℝ) (𝟙[d_z, k] : ℝ ^ [d_z, k]),
    hsmul A_l.sum₁ (A.diag.exp[k:n] : Fin (n - k) → ℝ) (𝟙[d_z, n - k] : ℝ ^ [d_z, n - k]),
    Matrix.transpose_add, Matrix.transpose_add, hDslice, hDtail]
  change (S.softmax * V') i a ≈ ↑((Matrix.vstack ((A_h * (V[k:n] : ℝ ^ [n - k, d_z]) + ((D[:k] : ℝ ^ [k, d_z]) ⊙ (V[:k] : ℝ ^ [k, d_z]) : ℝ ^ [k, d_z])) / ((A_h.sum₁ • (𝟙[d_z, k] : ℝ ^ [d_z, k]))ᵀ + (D[:k] : ℝ ^ [k, d_z]))) ((A_l * (V[:k] : ℝ ^ [k, d_z]) + ((D[k:n] : ℝ ^ [n - k, d_z]) ⊙ (V[k:n] : ℝ ^ [n - k, d_z]) : ℝ ^ [n - k, d_z])) / ((A_l.sum₁ • (𝟙[d_z, n - k] : ℝ ^ [d_z, n - k]))ᵀ + (D[k:n] : ℝ ^ [n - k, d_z]))) : ℝ ^ [n, d_z]) i a)
  have hS (j : Fin n) : S i j = ↑(A i j) + (Ξ i j - 1) * ∞ := by
    simp [S, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_scalar_apply, Matrix.of_apply]
  have hmask (j : Fin n) : (Ξ i j - 1) * ∞ = if keep j then (0 : ℝ*) else -∞ := by
    have hΞ : Ξ i j = if i = j ∨ ¬((i : ℕ) < k ↔ (j : ℕ) < k) then (1 : ℝ*) else 0 := by
      have hnm : k + (n - k) = n := Nat.add_sub_of_le k_n
      have hcast {p p' q q' : ℕ} (hp : p = p') (hq : q = q')
        (M : ℝ* ^ [p, q]) (x : Fin p') (y : Fin q') :
        (cast (congrArg₂ (fun a b => ℝ* ^ [a, b]) hp hq) M) x y =
          M ⟨x, hp ▸ x.isLt⟩ ⟨y, hq ▸ y.isLt⟩ := by
        subst hp
        subst hq
        rfl
      simp only [Ξ, hcast hnm hnm, Matrix.vstack, Matrix.hstack, Matrix.of_apply,
        Matrix.add_apply, Matrix.one_apply]
      split_ifs <;> simp <;> omega
    simp only [hΞ, keep, decide_eq_true_eq]
    split_ifs <;> simp
  have hexp (j : Fin n) : Exp.exp (S i j) ≈ ↑(e j) := by
    rw [hS j, hmask j]
    dsimp only [e]
    split_ifs with hkeep
    ·
      simp only [_root_.add_zero]
      exact XEq.of.Eq (by simpa [Exp.exp] using ExpOfReal.eq.OfRealExp (A i j))
    ·
      exact XEqExpAdd_NegInfty0 (A i j)
  have hdiag : keep i = true := by
    simp [keep]
  have hediag : e i = Real.exp (A i i) := by
    simp [e, hdiag]
  have hnn (j : Fin n) : 0 ≤ e j := by
    simp [e]
    split
    ·
      exact (Real.exp_pos _).le
    ·
      rfl
  have hpos : 0 < den := by
    exact lt_of_lt_of_le (hediag.symm ▸ Real.exp_pos _)
      (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))
  have hsumexp : (∑ j : Fin n, Exp.exp (S i j)) ≈ ↑den := by
    have hnot (j : Fin n) := NotInfinite (e j)
    have hsum := XEqSumS.of.All_XEq.OrAll_NotInfinite (Or.inl hnot) hexp
    refine hsum.trans (XEq.of.Eq ?_)
    have hDe : (∑ j : Fin n, e j) = den := rfl
    rw [← hDe]
    exact (map_sum Hyperreal.coeRingHom.toRingHom (fun j : Fin n => e j) Finset.univ).symm
  have hden : ¬(0 < ArchimedeanClass.mk (den : ℝ*)) :=
    NotInfinitesimal.of.Ne_0 (ne_of_gt hpos)
  have hdiv (j : Fin n) :
    Exp.exp (S i j) / ∑ j' : Fin n, Exp.exp (S i j') ≈ ↑(e j) / ↑den :=
    XEqDivS.of.XEq.XEq.NotInfinitesimal hden (hexp j) hsumexp
  have hweight (j : Fin n) : ↑(e j) / ↑den = ↑(e j / den) := rfl
  have hprod (j : Fin n) :
    ↑(e j) / ↑den * (V j a : ℝ*) = ↑(e j / den * V j a) := by
    rw [hweight j]
    rfl
  have hV (j : Fin n) : V' j a = (V j a : ℝ*) := by
    simp only [V', Matrix.of_apply]
  have hmul (j : Fin n) :
    Exp.exp (S i j) / (∑ j' : Fin n, Exp.exp (S i j')) * V' j a ≈
      ↑(e j) / ↑den * (V j a : ℝ*) := by
    rw [hV j]
    apply XEqMulS.of.XEq.XEq.Imp_XEqInvS.Imp_XEqInvS
    ·
      intro hinf
      exact absurd hinf (NotInfinite (V j a))
    ·
      intro hinf
      exact absurd hinf (NotInfinite (e j / den))
    ·
      exact hdiv j
    ·
      exact XEq.of.Eq rfl
  have hsoft (j : Fin n) :
    (S.softmax) i j = Exp.exp (S i j) / ∑ j' : Fin n, Exp.exp (S i j') := by
    unfold Matrix.softmax
    simp only [Matrix.of_apply]
    unfold Function.softmax HDiv.hDiv instHDivFintypeFun Exp.exp instExpPi
    dsimp
    rw [Function.sum, finsum_eq_sum_of_fintype]
    unfold HDiv.hDiv Exp.exp
    rfl
  have hmulM :
    (S.softmax * V') i a =
      ∑ j : Fin n,
        Exp.exp (S i j) / (∑ j' : Fin n, Exp.exp (S i j')) * V' j a := by
    simp [Matrix.mul_apply, hsoft]
  have hnotB (j : Fin n) :
    ¬(ArchimedeanClass.mk (↑(e j) / ↑den * (V j a : ℝ*)) < 0) := by
    rw [hprod j]
    exact NotInfinite _
  rw [hmulM]
  refine (XEqSumS.of.All_XEq.OrAll_NotInfinite (Or.inl hnotB) hmul).trans (XEq.of.Eq ?_)
  have hreal :
    (∑ j : Fin n, e j / den * V j a) = (Matrix.vstack ((A_h * (V[k:n] : ℝ ^ [n - k, d_z]) + ((D[:k] : ℝ ^ [k, d_z]) ⊙ (V[:k] : ℝ ^ [k, d_z]) : ℝ ^ [k, d_z])) / ((A_h.sum₁ • (𝟙[d_z, k] : ℝ ^ [d_z, k]))ᵀ + (D[:k] : ℝ ^ [k, d_z]))) ((A_l * (V[:k] : ℝ ^ [k, d_z]) + ((D[k:n] : ℝ ^ [n - k, d_z]) ⊙ (V[k:n] : ℝ ^ [n - k, d_z]) : ℝ ^ [n - k, d_z])) / ((A_l.sum₁ • (𝟙[d_z, n - k] : ℝ ^ [d_z, n - k]))ᵀ + (D[k:n] : ℝ ^ [n - k, d_z]))) : ℝ ^ [n, d_z]) i a := by
    have hblock :
      (Matrix.vstack ((A_h * (V[k:n] : ℝ ^ [n - k, d_z]) + ((D[:k] : ℝ ^ [k, d_z]) ⊙ (V[:k] : ℝ ^ [k, d_z]) : ℝ ^ [k, d_z])) / ((A_h.sum₁ • (𝟙[d_z, k] : ℝ ^ [d_z, k]))ᵀ + (D[:k] : ℝ ^ [k, d_z]))) ((A_l * (V[:k] : ℝ ^ [k, d_z]) + ((D[k:n] : ℝ ^ [n - k, d_z]) ⊙ (V[k:n] : ℝ ^ [n - k, d_z]) : ℝ ^ [n - k, d_z])) / ((A_l.sum₁ • (𝟙[d_z, n - k] : ℝ ^ [d_z, n - k]))ᵀ + (D[k:n] : ℝ ^ [n - k, d_z]))) : ℝ ^ [n, d_z]) =
        Matrix.reindex (finCongr (Nat.add_sub_of_le k_n)) (Equiv.refl (Fin d_z))
          (Matrix.vstack ((A_h * (V[k:n] : ℝ ^ [n - k, d_z]) + ((D[:k] : ℝ ^ [k, d_z]) ⊙ (V[:k] : ℝ ^ [k, d_z]) : ℝ ^ [k, d_z])) / ((A_h.sum₁ • (𝟙[d_z, k] : ℝ ^ [d_z, k]))ᵀ + (D[:k] : ℝ ^ [k, d_z]))) ((A_l * (V[:k] : ℝ ^ [k, d_z]) + ((D[k:n] : ℝ ^ [n - k, d_z]) ⊙ (V[k:n] : ℝ ^ [n - k, d_z]) : ℝ ^ [n - k, d_z])) / ((A_l.sum₁ • (𝟙[d_z, n - k] : ℝ ^ [d_z, n - k]))ᵀ + (D[k:n] : ℝ ^ [n - k, d_z])))) := by
      simpa using
        CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
          (Nat.add_sub_of_le k_n) (Matrix.vstack ((A_h * (V[k:n] : ℝ ^ [n - k, d_z]) + ((D[:k] : ℝ ^ [k, d_z]) ⊙ (V[:k] : ℝ ^ [k, d_z]) : ℝ ^ [k, d_z])) / ((A_h.sum₁ • (𝟙[d_z, k] : ℝ ^ [d_z, k]))ᵀ + (D[:k] : ℝ ^ [k, d_z]))) ((A_l * (V[:k] : ℝ ^ [k, d_z]) + ((D[k:n] : ℝ ^ [n - k, d_z]) ⊙ (V[k:n] : ℝ ^ [n - k, d_z]) : ℝ ^ [n - k, d_z])) / ((A_l.sum₁ • (𝟙[d_z, n - k] : ℝ ^ [d_z, n - k]))ᵀ + (D[k:n] : ℝ ^ [n - k, d_z]))))
    have fin_eta (j : Fin n) (k : (j : ℕ) < n) : (⟨(j : ℕ), k⟩ : Fin n) = j := Fin.ext rfl
    have hb (hi : (i : ℕ) < k) :
      (Matrix.vstack ((A_h * (V[k:n] : ℝ ^ [n - k, d_z]) + ((D[:k] : ℝ ^ [k, d_z]) ⊙ (V[:k] : ℝ ^ [k, d_z]) : ℝ ^ [k, d_z])) / ((A_h.sum₁ • (𝟙[d_z, k] : ℝ ^ [d_z, k]))ᵀ + (D[:k] : ℝ ^ [k, d_z]))) ((A_l * (V[:k] : ℝ ^ [k, d_z]) + ((D[k:n] : ℝ ^ [n - k, d_z]) ⊙ (V[k:n] : ℝ ^ [n - k, d_z]) : ℝ ^ [n - k, d_z])) / ((A_l.sum₁ • (𝟙[d_z, n - k] : ℝ ^ [d_z, n - k]))ᵀ + (D[k:n] : ℝ ^ [n - k, d_z]))) : ℝ ^ [n, d_z]) i a =
        (∑ j : Fin (n - k), A_h ⟨i, hi⟩ j * V ⟨k + j, by omega⟩ a + D i a * V i a) / (D i a + ∑ j : Fin (n - k), A_h ⟨i, hi⟩ j) := by
      rw [hblock]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack,
        Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm,
        Equiv.refl_apply, dite_eq_left hi]
      rw [htop ⟨i, hi⟩ a]
      simp only [topOld, Matrix.mul_apply,
        Matrix.add_apply, Matrix.hadamard_apply, hVt, hVh, hDh, Matrix.sum₁_apply,
        Matrix.div_matrix_apply, Matrix.transpose_apply, Matrix.vec_smul_apply,
        Matrix.of_apply, Nat.cast_one, mul_one, fin_eta]
    have hb' (hi : ¬ (i : ℕ) < k) :
      (Matrix.vstack ((A_h * (V[k:n] : ℝ ^ [n - k, d_z]) + ((D[:k] : ℝ ^ [k, d_z]) ⊙ (V[:k] : ℝ ^ [k, d_z]) : ℝ ^ [k, d_z])) / ((A_h.sum₁ • (𝟙[d_z, k] : ℝ ^ [d_z, k]))ᵀ + (D[:k] : ℝ ^ [k, d_z]))) ((A_l * (V[:k] : ℝ ^ [k, d_z]) + ((D[k:n] : ℝ ^ [n - k, d_z]) ⊙ (V[k:n] : ℝ ^ [n - k, d_z]) : ℝ ^ [n - k, d_z])) / ((A_l.sum₁ • (𝟙[d_z, n - k] : ℝ ^ [d_z, n - k]))ᵀ + (D[k:n] : ℝ ^ [n - k, d_z]))) : ℝ ^ [n, d_z]) i a =
        (∑ j : Fin k, A_l ⟨i - k, by omega⟩ j * V ⟨j, by omega⟩ a + D i a * V i a) / (D i a + ∑ j : Fin k, A_l ⟨i - k, by omega⟩ j) := by
      rw [hblock]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack,
        Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm,
        Equiv.refl_apply, dite_eq_right hi]
      rw [hbot ⟨i - k, by omega⟩ a]
      simp only [botOld,
        Matrix.mul_apply, Matrix.add_apply, Matrix.hadamard_apply, hVt, hVh, hDt,
        Matrix.sum₁_apply, Matrix.div_matrix_apply, Matrix.transpose_apply,
        Matrix.vec_smul_apply, Matrix.of_apply, Nat.cast_one, mul_one, fin_eta,
        Nat.add_sub_of_le (not_lt.mp hi)]
    have hsplit (f : Fin n → ℝ) :
      (∑ j : Fin n, f j) =
        (∑ j : Fin k, f ⟨j, by omega⟩) + ∑ j : Fin (n - k), f ⟨k + j, by omega⟩ := by
      have hcast : k + (n - k) = n := Nat.add_sub_of_le k_n
      let e : (Fin k ⊕ Fin (n - k)) ≃ Fin n :=
        finSumFinEquiv.trans (Fin.castOrderIso hcast)
      rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun x => rfl)]
      rw [Fintype.sum_sum_type]
      congr 1
    dsimp only [den]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    if hi : (i : ℕ) < k then
      have hoff (j : Fin k) (hji : j ≠ ⟨i, by omega⟩) : keep ⟨j, by omega⟩ = false := by
        simp only [keep, decide_eq_false_iff_not]
        rintro (k | k)
        · exact hji (Fin.ext (by simpa using (congrArg Fin.val k).symm))
        · exact k (iff_of_true hi j.isLt)
      have hleft_num :
        (∑ j : Fin k, e ⟨j, by omega⟩ * V ⟨j, by omega⟩ a) =
          Real.exp (A i i) * V i a := by
        rw [Finset.sum_eq_single ⟨i, by omega⟩]
        ·
          have hk : keep ⟨i, by omega⟩ = true := by simp [keep]
          simp [e, hk]
        ·
          intro j _ hji
          simp [e, hoff j hji]
        ·
          intro k
          exact absurd (Finset.mem_univ _) k
      have hleft_den : (∑ j : Fin k, e ⟨j, by omega⟩) = Real.exp (A i i) := by
        rw [Finset.sum_eq_single ⟨i, by omega⟩]
        ·
          have hk : keep ⟨i, by omega⟩ = true := by simp [keep]
          simp [e, hk]
        ·
          intro j _ hji
          simp [e, hoff j hji]
        ·
          intro k
          exact absurd (Finset.mem_univ _) k
      have htail (j : Fin (n - k)) : keep ⟨k + j, by omega⟩ = true := by
        simp only [keep, decide_eq_true_eq]
        right
        intro hiff
        exact absurd (hiff.mp hi) (by omega)
      have htail_num :
        (∑ j : Fin (n - k), e ⟨k + j, by omega⟩ * V ⟨k + j, by omega⟩ a) =
          ∑ j : Fin (n - k), A_h ⟨i, by omega⟩ j * V ⟨k + j, by omega⟩ a := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [e, htail j, ite_true]
        rfl
      have htail_den :
        (∑ j : Fin (n - k), e ⟨k + j, by omega⟩) =
          ∑ j : Fin (n - k), A_h ⟨i, by omega⟩ j := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [e, htail j, ite_true]
        rfl
      rw [hb hi, hsplit (fun j => e j * V j a), hsplit e,
        hleft_num, htail_num, hleft_den, htail_den]
      simp only [D, Matrix.transpose_apply, Matrix.vec_smul_apply, Matrix.diag_apply,
        Function.exp, Exp.exp, Matrix.of_apply]
      ring
    else
      have hle : k ≤ (i : ℕ) := not_lt.mp hi
      have hi_eq : (⟨k + (i - k), by omega⟩ : Fin n) = i :=
        Fin.ext (by simp [Nat.add_sub_of_le hle])
      have hkeep (j : Fin k) : keep ⟨j, by omega⟩ = true := by
        simp only [keep, decide_eq_true_eq]
        right
        intro hiff
        exact absurd (hiff.mpr j.isLt) hi
      have hleft_num :
        (∑ j : Fin k, e ⟨j, by omega⟩ * V ⟨j, by omega⟩ a) =
          ∑ j : Fin k, A_l ⟨i - k, by omega⟩ j * V ⟨j, by omega⟩ a := by
        apply Finset.sum_congr rfl
        intro j _
        have hAj : A_l ⟨i - k, by omega⟩ j = Real.exp (A i ⟨j, by omega⟩) := by
          change Real.exp (A ⟨k + (i - k), by omega⟩ ⟨j, by omega⟩) = _
          rw [hi_eq]
        simp only [e, hkeep j, ite_true, hAj]
      have hleft_den :
        (∑ j : Fin k, e ⟨j, by omega⟩) =
          ∑ j : Fin k, A_l ⟨i - k, by omega⟩ j := by
        apply Finset.sum_congr rfl
        intro j _
        have hAj : A_l ⟨i - k, by omega⟩ j = Real.exp (A i ⟨j, by omega⟩) := by
          change Real.exp (A ⟨k + (i - k), by omega⟩ ⟨j, by omega⟩) = _
          rw [hi_eq]
        simp only [e, hkeep j, ite_true, hAj]
      have hoff (j : Fin (n - k)) (hjne : j ≠ ⟨i - k, by omega⟩) :
        keep ⟨k + j, by omega⟩ = false := by
        simp only [keep, decide_eq_false_iff_not]
        rintro (k | k)
        ·
          apply hjne
          apply Fin.ext
          have := congrArg Fin.val k
          simp only at this ⊢
          omega
        · exact k (iff_of_false hi (by omega))
      have htail_num :
        (∑ j : Fin (n - k), e ⟨k + j, by omega⟩ * V ⟨k + j, by omega⟩ a) =
          Real.exp (A i i) * V i a := by
        rw [Finset.sum_eq_single ⟨i - k, by omega⟩]
        ·
          have hk : keep ⟨k + (i - k), by omega⟩ = true := by
            simp only [keep, decide_eq_true_eq]
            exact Or.inl hi_eq.symm
          simp only [e, hk, ite_true]
          rw [hi_eq]
        ·
          intro j _ hji
          simp [e, hoff j hji]
        ·
          intro k
          exact absurd (Finset.mem_univ _) k
      have htail_den :
        (∑ j : Fin (n - k), e ⟨k + j, by omega⟩) =
          Real.exp (A i i) := by
        rw [Finset.sum_eq_single ⟨i - k, by omega⟩]
        ·
          have hk : keep ⟨k + (i - k), by omega⟩ = true := by
            simp only [keep, decide_eq_true_eq]
            exact Or.inl hi_eq.symm
          simp only [e, hk, ite_true]
          rw [hi_eq]
        ·
          intro j _ hji
          simp [e, hoff j hji]
        ·
          intro k
          exact absurd (Finset.mem_univ _) k
      rw [hb' hi, hsplit (fun j => e j * V j a), hsplit e,
        hleft_num, htail_num, hleft_den, htail_den]
      simp only [D, Matrix.transpose_apply, Matrix.vec_smul_apply, Matrix.diag_apply,
        Function.exp, Exp.exp, Matrix.of_apply]
      ring
  rw [Finset.sum_congr rfl (fun j _ => hprod j)]
  refine (map_sum Hyperreal.coeRingHom.toRingHom
    (fun j : Fin n => e j / den * V j a) Finset.univ).symm.trans ?_
  rw [hreal]
  rfl


-- created on 2021-01-02
-- updated on 2026-12-14
