import Def.LinearAlgebra.Matrix.VStack
import Def.Matrix.Matrix
import Mathlib.Data.Fintype.Basic
import Theorem.Matrix.EqSum₁.Type
import Instance.HDiv.Matrix.Matrix.Matrix
import Instance.HMul.Matrix_Fin.Matrix_Fin.Matrix_Fin
import Theorem.Matrix_Fin.Eq_Add_IteLt.Fin.Fin.Matrix_Fin
import Instance.LinearAlgebra.Matrix.FunSlice
import Mathlib.LinearAlgebra.Matrix.Defs
import Theorem.Matrix.Eq_Div.Type.Type.Type
import Theorem.Matrix.Eq_Mul.Type.Type.Type
import Theorem.Matrix.Eq_Sub.Type.Type.Type
import Instance.LinearAlgebra.Matrix.IsClose
import Theorem.Matrix.Eq_Mul.Type.Type.Function
import Lemma.Hyperreal.OfRealExp.eq.ExpOfReal
import Lemma.Hyperreal.XEq.of.Eq
import Lemma.Hyperreal.XEqSumS.of.All_XEq.OrAll_NotInfinite
import Lemma.Hyperreal.XEqDivS.of.XEq.XEq.NotInfinitesimal
import Lemma.Hyperreal.XEqExpAdd_NegInfty0
import Lemma.List.LengthSlice.eq.Min
import Lemma.List.LengthSlice.eq.SubMin
import Lemma.Vector.EqGetIndices.of.Lt_Min
import Lemma.Vector.EqResize
import Lemma.Vector.GetGetSlice.eq.Get_Add.of.GtSubMin
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Syntax.LinearAlgebra.Matrix.Ones
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix Vector Hyperreal List
open scoped Matrix


private lemma resize_of_eq_apply
  [Zero α]
  {m N : ℕ}
-- given
  (h : N = m)
  (v : Fin m → α)
  (i : Fin N) :
-- imply
  v.resize N i = v[i.cast h] := by
-- proof
  subst N
  simp [Vector.EqResize.fun v]

private lemma hmul_eq_mul_reindex
  [Mul α] [AddCommMonoid α]
  {l m m' n : ℕ}
-- given
  (h : m' = m)
  (A : α ^ [l, m])
  (B : α ^ [m', n]) :
-- imply
  A * B = A * Matrix.reindex (finCongr h) (Equiv.refl (Fin n)) B := by
-- proof
  subst m'
  ext i k
  simp only [HMul.hMul, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    finCongr_symm, finCongr_apply, Equiv.refl_symm, Equiv.refl_apply]
  let N := max m m
  have hN : N = m := Nat.max_self m
  let e : Fin N ≃ Fin m := finCongr hN
  calc
    _ = (∑ j, (fun x => A i x).resize N j * (fun x => B x k).resize N j) := rfl
    _ = ∑ j, A i (Fin.cast hN j) * B (Fin.cast hN j) k := by
      apply Finset.sum_congr rfl
      intro j _
      rw [resize_of_eq_apply hN, resize_of_eq_apply hN]
      rfl
    _ = ∑ x : Fin m, A i x * B x k :=
      Fintype.sum_equiv e (fun j => A i (Fin.cast hN j) * B (Fin.cast hN j) k)
        (fun x => A i x * B x k) (fun _ => rfl)

private lemma hadd_eq_add_reindex
  [Add α] [Zero α]
  {l l' n : ℕ}
-- given
  (h : l' = l)
  (A : α ^ [l, n])
  (B : α ^ [l', n]) :
-- imply
  A + B = A + Matrix.reindex (finCongr h) (Equiv.refl (Fin n)) B := by
-- proof
  subst l'
  ext i j
  simp only [Matrix.add_fin_left_apply, Matrix.add_apply, dite_eq_left i.isLt,
    Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
    Equiv.refl_symm, Equiv.refl_apply]
  exact congrArg (fun k => A i j + B k j) (Fin.ext rfl)

/--
py: `softmax(Q @ K.T / sqrt(d_z) + (-1 + [[0, 1], [1, 0]] + Identity(n)) * oo) @ V`, where the block matrix has zeros on the
`h × h` and `(n-h) × (n-h)` diagonal blocks and ones elsewhere, `I` is the identity matrix and `1` the all-ones matrix,
so the mask equals `Ξ - 1` entrywise (in Lean `HSub (Matrix) α` is entrywise scalar subtraction, so `Ξ` carries the
identity and `1` the all-ones matrix). With `A = Q Kᵀ/√d_z` and the py definitions
\(D = (\exp(\operatorname{ReducedSum}(Q K)/\sqrt{d_z}) 1_{d_z,n})^{\top}\), i.e. \(D_{ia} = e^{A_{ii}}\),
\(Ah = \exp(Q_{:h} K_{h:}^{\top}/\sqrt{d_z})\), i.e. \(Ah_{ij} = e^{A_{i,h+j}}\),
\(Al = \exp(Q_{h:} K_{:h}^{\top}/\sqrt{d_z})\), i.e. \(Al_{ij} = e^{A_{h+i,j}}\), the hyperreal masked softmax satisfies
\[
\operatorname{softmax}(A + (\Xi - 1)\infty) V \approx \begin{bmatrix}
\dfrac{Ah \times V_{h:} + D_{:h} V_{:h}}{\sum Ah + D_{:h}} \\[2mm]
\dfrac{Al \times V_{:h} + D_{h:} V_{h:}}{\sum Al + D_{h:}}
\end{bmatrix}.
\]
The py hypothesis `h ∈ Range(1, n)` becomes `h < n` here; the proof does not need `1 ≤ h`.
The py slices are written with the repository's slice notation; `V[h:n]`/`D[h:n]` make the stop `n` explicit.
A slice has row type `Fin (Slice.length s n)`, which is only propositionally equal to `h` (resp. `n - h`).
The heterogeneous matrix product and left-biased addition accept those raw slice shapes directly; the proof transports
them across `hl`/`ht` to the reindexed matrices used by the indexing calculation.
As in py, the two blocks are stacked with `vstack`; in Lean `Matrix.vstack` returns `Fin (h + (n - h))` rows,
so the result is `Matrix.reindex`ed to `Fin n`. The denominators `∑Ah`, `∑Al` are the py `ReducedSum`
row sums `Matrix.sum₁`, broadcast across the `d_z` columns.
-/
@[path]
private lemma main
  {n h d_z : ℕ}
-- given
  (hn : h < n)
  (Q K V : ℝ ^ [n, d_z]) :
-- imply
  let A : ℝ ^ [n, n] := Q * Kᵀ / √(d_z : ℝ)
  let Ξ : ℝ* ^ [n, n] := Matrix.of fun i j : Fin n => if i = j ∨ ¬((i : ℕ) < h ↔ (j : ℕ) < h) then (1 : ℝ*) else 0
  let D : ℝ ^ [n, d_z] := Matrix.of fun (i : Fin n) (_ : Fin d_z) => Real.exp (A i i)
  let Ah : ℝ ^ [h, n - h] := Matrix.of fun (i : Fin h) (j : Fin (n - h)) => Real.exp (A ⟨i, by omega⟩ ⟨h + j, by omega⟩)
  let Al : ℝ ^ [n - h, h] := Matrix.of fun (i : Fin (n - h)) (j : Fin h) => Real.exp (A ⟨h + i, by omega⟩ ⟨j, by omega⟩)
  let top : ℝ ^ [h, d_z] :=
    (Ah * Matrix.of V[h:n] + Matrix.of D[:h] ⊙ Matrix.of V[:h]) /
    ((Ah.sum₁ • (𝟙[d_z, h] : ℝ ^ [d_z, h]))ᵀ + Matrix.of D[:h])
  let bot : ℝ ^ [n - h, d_z] :=
    (Al * Matrix.of V[:h] + Matrix.of D[h:n] ⊙ Matrix.of V[h:n]) /
    ((Al.sum₁ • (𝟙[d_z, n - h] : ℝ ^ [d_z, n - h]))ᵀ + Matrix.of D[h:n])
  let block : ℝ ^ [n, d_z] := Matrix.reindex (finCongr (Nat.add_sub_of_le (le_of_lt hn))) (Equiv.refl (Fin d_z)) (Matrix.vstack top bot)
  (((A : ℝ* ^ [n, n]) + (Ξ - 1) * ∞).softmax * (V : ℝ* ^ [n, d_z])) ≈ ↑block := by
-- proof
  intro A Ξ D Ah Al top bot block i a
  let hl : Slice.length ⟨(0 : ℤ), (h : ℤ), 1⟩ n = h :=
    by simp [LengthSlice.eq.Min, Nat.min_eq_left (le_of_lt hn)]
  let ht : Slice.length ⟨(h : ℤ), (n : ℤ), 1⟩ n = n - h :=
    by simp [LengthSlice.eq.SubMin]
  let Vh : ℝ ^ [h, d_z] := Matrix.reindex (finCongr hl) (Equiv.refl (Fin d_z)) (Matrix.of V[:h])
  let Vt : ℝ ^ [n - h, d_z] := Matrix.reindex (finCongr ht) (Equiv.refl (Fin d_z)) (Matrix.of V[h:n])
  let Dh : ℝ ^ [h, d_z] := Matrix.reindex (finCongr hl) (Equiv.refl (Fin d_z)) (Matrix.of D[:h])
  let Dt : ℝ ^ [n - h, d_z] := Matrix.reindex (finCongr ht) (Equiv.refl (Fin d_z)) (Matrix.of D[h:n])
  let topOld : ℝ ^ [h, d_z] := (Ah * Vt + Dh ⊙ Vh) / (Dh + (Ah.sum₁ • (𝟙[d_z, h] : ℝ ^ [d_z, h]))ᵀ)
  let botOld : ℝ ^ [n - h, d_z] := (Al * Vh + Dt ⊙ Vt) / (Dt + (Al.sum₁ • (𝟙[d_z, n - h] : ℝ ^ [d_z, n - h]))ᵀ)
  have hVh : ∀ (x : Fin h) (a : Fin d_z), Vh x a = V ⟨x, by omega⟩ a := by
    intro x a
    simp only [Vh, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.refl_symm, Equiv.refl_apply]
    rw [show ((finCongr hl).symm x : Fin (Slice.length ⟨(0 : ℤ), (h : ℤ), 1⟩ n)) =
        ⟨(x : ℕ), by simp [LengthSlice.eq.Min, Nat.min_eq_left (le_of_lt hn)]⟩
      from Fin.ext (by simp [finCongr_symm, finCongr_apply, Fin.val_cast])]
    refine congrArg (fun g : Fin d_z → ℝ => g[a]) ?_
    refine congrArg V ?_
    apply Fin.ext
    simpa [GetElem.fin] using Vector.EqGetIndices.of.Lt_Min.fun
      (n := h) (m := n) (i := (x : ℕ)) (by simp [Nat.min_eq_left (le_of_lt hn)])
  have hVt : ∀ (x : Fin (n - h)) (a : Fin d_z), Vt x a = V ⟨h + x, by omega⟩ a := by
    intro x a
    simp only [Vt, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply]
    exact congrFun (Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
      (m := n) (n := n) (j := h) (i := (x : ℕ)) (by simp) V) a
  have hDh : ∀ (x : Fin h) (a : Fin d_z), Dh x a = D ⟨x, by omega⟩ a := by
    intro x a
    simp only [Dh, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.refl_symm, Equiv.refl_apply]
    rw [show ((finCongr hl).symm x : Fin (Slice.length ⟨(0 : ℤ), (h : ℤ), 1⟩ n)) =
        ⟨(x : ℕ), by simp [LengthSlice.eq.Min, Nat.min_eq_left (le_of_lt hn)]⟩
      from Fin.ext (by simp [finCongr_symm, finCongr_apply, Fin.val_cast])]
    refine congrArg (fun g : Fin d_z → ℝ => g[a]) ?_
    refine congrArg D ?_
    apply Fin.ext
    simpa [GetElem.fin] using Vector.EqGetIndices.of.Lt_Min.fun
      (n := h) (m := n) (i := (x : ℕ)) (by simp [Nat.min_eq_left (le_of_lt hn)])
  have hDt : ∀ (x : Fin (n - h)) (a : Fin d_z), Dt x a = D ⟨h + x, by omega⟩ a := by
    intro x a
    simp only [Dt, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply]
    exact congrFun (Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
      (m := n) (n := n) (j := h) (i := (x : ℕ)) (by simp) D) a
  have htop (x : Fin h) (a : Fin d_z) : top x a = topOld x a := by
    have hmul := hmul_eq_mul_reindex ht Ah (Matrix.of V[h:n])
    have hnum := hadd_eq_add_reindex hl (Ah * Vt)
      (Matrix.of D[:h] ⊙ Matrix.of V[:h])
    have hden := hadd_eq_add_reindex hl
      ((Ah.sum₁ • (𝟙[d_z, h] : ℝ ^ [d_z, h]))ᵀ) (Matrix.of D[:h])
    have hre : Matrix.reindex (finCongr hl) (Equiv.refl (Fin d_z))
      (Matrix.of D[:h] ⊙ Matrix.of V[:h]) = Dh ⊙ Vh := by
      ext y b
      rfl
    dsimp only [top]
    rw [hmul, hnum, hden, hre]
    change ((Ah * Vt + Dh ⊙ Vh) /
    ((Ah.sum₁ • (𝟙[d_z, h] : ℝ ^ [d_z, h]))ᵀ + Dh)) x a = topOld x a
    rw [_root_.add_comm (Ah.sum₁ • (𝟙[d_z, h] : ℝ ^ [d_z, h]))ᵀ Dh]
  have hbot (x : Fin (n - h)) (a : Fin d_z) : bot x a = botOld x a := by
    have hmul := hmul_eq_mul_reindex hl Al (Matrix.of V[:h])
    have hnum := hadd_eq_add_reindex ht (Al * Vh)
      (Matrix.of D[h:n] ⊙ Matrix.of V[h:n])
    have hden := hadd_eq_add_reindex ht
      ((Al.sum₁ • (𝟙[d_z, n - h] : ℝ ^ [d_z, n - h]))ᵀ) (Matrix.of D[h:n])
    have hre : Matrix.reindex (finCongr ht) (Equiv.refl (Fin d_z))
      (Matrix.of D[h:n] ⊙ Matrix.of V[h:n]) = Dt ⊙ Vt := by
      ext y b
      rfl
    dsimp only [bot]
    rw [hmul, hnum, hden, hre]
    change ((Al * Vh + Dt ⊙ Vt) /
    ((Al.sum₁ • (𝟙[d_z, n - h] : ℝ ^ [d_z, n - h]))ᵀ + Dt)) x a = botOld x a
    rw [_root_.add_comm (Al.sum₁ • (𝟙[d_z, n - h] : ℝ ^ [d_z, n - h]))ᵀ Dt]
  let keep (j : Fin n) : Bool := decide (i = j ∨ ¬((i : ℕ) < h ↔ (j : ℕ) < h))
  let e (j : Fin n) : ℝ := if keep j then Real.exp (A i j) else 0
  let den : ℝ := ∑ j, e j
  let S : ℝ* ^ [n, n] := (Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + (Ξ - 1) * ∞
  let V' : ℝ* ^ [n, d_z] := Matrix.of fun (p : Fin n) (q : Fin d_z) => (V p q : ℝ*)
  change (S.softmax * V') i a ≈ ↑(block i a)
  have hS (j : Fin n) : S i j = ↑(A i j) + (Ξ i j - 1) * ∞ := by
    simp only [S, Matrix.add_apply, Matrix.sub_scalar_apply, Matrix.mul_scalar_apply, Matrix.of_apply]
  have hmask (j : Fin n) : (Ξ i j - 1) * ∞ = if keep j then (0 : ℝ*) else -∞ := by
    simp only [Ξ, keep, Matrix.of_apply, decide_eq_true_eq]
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
    (∑ j : Fin n, e j / den * V j a) = block i a := by
    have hb (hi : (i : ℕ) < h) :
      block i a =
        (∑ j : Fin (n - h), Ah ⟨i, hi⟩ j * V ⟨h + j, by omega⟩ a + D i a * V i a) / (D i a + ∑ j : Fin (n - h), Ah ⟨i, hi⟩ j) := by
      simp only [block, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack,
        Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm,
        Equiv.refl_apply, dite_eq_left hi, htop ⟨i, hi⟩ a, topOld, Matrix.mul_apply,
        Matrix.add_apply, Matrix.hadamard_apply, hVt, hVh, hDh, Matrix.sum₁_apply,
        Matrix.div_matrix_apply, Matrix.transpose_apply, Matrix.vec_smul_apply,
        Nat.cast_one, mul_one]
    have hb' (hi : ¬ (i : ℕ) < h) :
      block i a =
        (∑ j : Fin h, Al ⟨i - h, by omega⟩ j * V ⟨j, by omega⟩ a + D i a * V i a) / (D i a + ∑ j : Fin h, Al ⟨i - h, by omega⟩ j) := by
      simp only [block, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack,
        Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm,
        Equiv.refl_apply, dite_eq_right hi, hbot ⟨i - h, by omega⟩ a, botOld,
        Matrix.mul_apply, Matrix.add_apply, Matrix.hadamard_apply, hVt, hVh, hDt,
        Matrix.sum₁_apply, Matrix.div_matrix_apply, Matrix.transpose_apply,
        Matrix.vec_smul_apply, Nat.cast_one, mul_one,
        Nat.add_sub_of_le (not_lt.mp hi)]
    have hsplit (f : Fin n → ℝ) :
      (∑ j : Fin n, f j) =
        (∑ j : Fin h, f ⟨j, by omega⟩) + ∑ j : Fin (n - h), f ⟨h + j, by omega⟩ := by
      have hcast : h + (n - h) = n := Nat.add_sub_of_le (le_of_lt hn)
      let e : (Fin h ⊕ Fin (n - h)) ≃ Fin n :=
        finSumFinEquiv.trans (Fin.castOrderIso hcast)
      rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun x => rfl)]
      rw [Fintype.sum_sum_type]
      congr 1
    dsimp only [den]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    if hi : (i : ℕ) < h then
      have hoff (j : Fin h) (hji : j ≠ ⟨i, by omega⟩) : keep ⟨j, by omega⟩ = false := by
        simp only [keep, decide_eq_false_iff_not]
        rintro (h | h)
        · exact hji (Fin.ext (by simpa using (congrArg Fin.val h).symm))
        · exact h (iff_of_true hi j.isLt)
      have hleft_num :
        (∑ j : Fin h, e ⟨j, by omega⟩ * V ⟨j, by omega⟩ a) =
          Real.exp (A i i) * V i a := by
        rw [Finset.sum_eq_single ⟨i, by omega⟩]
        ·
          have hk : keep ⟨i, by omega⟩ = true := by simp [keep]
          simp [e, hk]
        ·
          intro j _ hji
          simp [e, hoff j hji]
        ·
          intro h
          exact absurd (Finset.mem_univ _) h
      have hleft_den : (∑ j : Fin h, e ⟨j, by omega⟩) = Real.exp (A i i) := by
        rw [Finset.sum_eq_single ⟨i, by omega⟩]
        ·
          have hk : keep ⟨i, by omega⟩ = true := by simp [keep]
          simp [e, hk]
        ·
          intro j _ hji
          simp [e, hoff j hji]
        ·
          intro h
          exact absurd (Finset.mem_univ _) h
      have htail (j : Fin (n - h)) : keep ⟨h + j, by omega⟩ = true := by
        simp only [keep, decide_eq_true_eq]
        right
        intro hiff
        exact absurd (hiff.mp hi) (by omega)
      have htail_num :
        (∑ j : Fin (n - h), e ⟨h + j, by omega⟩ * V ⟨h + j, by omega⟩ a) =
          ∑ j : Fin (n - h), Ah ⟨i, by omega⟩ j * V ⟨h + j, by omega⟩ a := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [e, htail j, ite_true]
        rfl
      have htail_den :
        (∑ j : Fin (n - h), e ⟨h + j, by omega⟩) =
          ∑ j : Fin (n - h), Ah ⟨i, by omega⟩ j := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [e, htail j, ite_true]
        rfl
      rw [hb hi, hsplit (fun j => e j * V j a), hsplit e,
        hleft_num, htail_num, hleft_den, htail_den]
      simp only [D, Matrix.of_apply]
      ring
    else
      have hle : h ≤ (i : ℕ) := not_lt.mp hi
      have hi_eq : (⟨h + (i - h), by omega⟩ : Fin n) = i :=
        Fin.ext (by simp [Nat.add_sub_of_le hle])
      have hkeep (j : Fin h) : keep ⟨j, by omega⟩ = true := by
        simp only [keep, decide_eq_true_eq]
        right
        intro hiff
        exact absurd (hiff.mpr j.isLt) hi
      have hleft_num :
        (∑ j : Fin h, e ⟨j, by omega⟩ * V ⟨j, by omega⟩ a) =
          ∑ j : Fin h, Al ⟨i - h, by omega⟩ j * V ⟨j, by omega⟩ a := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [e, hkeep j, ite_true, Al, Matrix.of_apply]
        rw [hi_eq]
      have hleft_den :
        (∑ j : Fin h, e ⟨j, by omega⟩) =
          ∑ j : Fin h, Al ⟨i - h, by omega⟩ j := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [e, hkeep j, ite_true, Al, Matrix.of_apply]
        rw [hi_eq]
      have hoff (j : Fin (n - h)) (hjne : j ≠ ⟨i - h, by omega⟩) :
        keep ⟨h + j, by omega⟩ = false := by
        simp only [keep, decide_eq_false_iff_not]
        rintro (h | h)
        ·
          apply hjne
          apply Fin.ext
          have := congrArg Fin.val h
          simp only at this ⊢
          omega
        · exact h (iff_of_false hi (by omega))
      have htail_num :
        (∑ j : Fin (n - h), e ⟨h + j, by omega⟩ * V ⟨h + j, by omega⟩ a) =
          Real.exp (A i i) * V i a := by
        rw [Finset.sum_eq_single ⟨i - h, by omega⟩]
        ·
          have hk : keep ⟨h + (i - h), by omega⟩ = true := by
            simp only [keep, decide_eq_true_eq]
            exact Or.inl hi_eq.symm
          simp only [e, hk, ite_true]
          rw [hi_eq]
        ·
          intro j _ hji
          simp [e, hoff j hji]
        ·
          intro h
          exact absurd (Finset.mem_univ _) h
      have htail_den :
        (∑ j : Fin (n - h), e ⟨h + j, by omega⟩) =
          Real.exp (A i i) := by
        rw [Finset.sum_eq_single ⟨i - h, by omega⟩]
        ·
          have hk : keep ⟨h + (i - h), by omega⟩ = true := by
            simp only [keep, decide_eq_true_eq]
            exact Or.inl hi_eq.symm
          simp only [e, hk, ite_true]
          rw [hi_eq]
        ·
          intro j _ hji
          simp [e, hoff j hji]
        ·
          intro h
          exact absurd (Finset.mem_univ _) h
      rw [hb' hi, hsplit (fun j => e j * V j a), hsplit e,
        hleft_num, htail_num, hleft_den, htail_den]
      simp only [D, Matrix.of_apply]
      ring
  rw [Finset.sum_congr rfl (fun j _ => hprod j)]
  refine (map_sum Hyperreal.coeRingHom.toRingHom
    (fun j : Fin n => e j / den * V j a) Finset.univ).symm.trans ?_
  rw [hreal]
  rfl


-- created on 2021-01-02
-- updated on 2026-12-14
