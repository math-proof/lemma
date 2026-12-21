import Syntax.LinearAlgebra.Matrix.Pow
import Def.Matrix_Fin.FunctionFinS
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
import Lemma.Vector.GetAppend.eq.Ite_Get
import Lemma.Vector.GetGet_Slice.eq.Get_Add
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Instance.CoeDep.Matrix_Fin.Type.Matrix_Fin
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyDivBandPartExp
open Hyperreal (coe_lt_omega coe_neg coe_sub)
open Matrix Vector
open scoped Matrix


private lemma first_max
  [NeZero n]
-- given
  (x : Fin n → ℝ*) :
-- imply
  (∀ j : Fin n, x[j] ≤ x[x.finArgmax]) ∧
    ∀ i : Fin n, (∀ j : Fin n, x[j] ≤ x[i]) → x.finArgmax ≤ i := by
-- proof
  have h : x.finArgmax ∈ Finset.univ.filter fun i : Fin n => ∀ j : Fin n, x[j] ≤ x[i] :=
    Finset.min'_mem _ _
  exact ⟨(Finset.mem_filter.mp h).2, fun i hi =>
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

private lemma same_order
  [NeZero n]
  {x y : Fin n → ℝ*}
-- given
  (h : ∀ i j : Fin n, x[i] ≤ x[j] ↔ y[i] ≤ y[j]) :
-- imply
  x.finArgmax = y.finArgmax :=
-- proof
  le_antisymm ((first_max x).2 _ fun j => (h _ _).mpr ((first_max y).1 j))
    ((first_max y).2 _ fun j => (h _ _).mp ((first_max x).1 j))

private lemma argmax_softmax
  [NeZero n]
-- given
  (x : Fin n → ℝ*) :
-- imply
  x.softmax.finArgmax = x.finArgmax := by
-- proof
  have hs : (Exp.exp x).sum > 0 := by
    rw [Function.sum, finsum_eq_sum_of_fintype]
    exact Finset.sum_pos (fun j _ => x[j].exp_pos) Finset.univ_nonempty
  apply same_order
  intro i j
  exact (div_le_div_iff_of_pos_right hs).trans Hyperreal.exp_strictMono.le_iff_le

private lemma argmax_shift
  [NeZero n] [NeZero l]
  {p : Fin n → ℝ*} {q : Fin l → ℝ*} {i : Fin n}
-- given
  (h_p : ∀ j : Fin n, ∀ _ : p[i] ≤ p[j], ∃ k : Fin l, p[j] = q[k] ∧ j.val + l = i.val + 1 + k.val)
  (h_q : ∀ k : Fin l, ∀ _ : p[i] ≤ q[k], ∃ j : Fin n, q[k] = p[j] ∧ j.val + l = i.val + 1 + k.val) :
-- imply
  (p.finArgmax.val : ℤ) - i.val = (q.finArgmax.val : ℤ) + 1 - l := by
-- proof
  obtain ⟨k, hk, ek⟩ := h_p p.finArgmax ((first_max p).1 i)
  obtain ⟨j, hj, ej⟩ := h_q q.finArgmax (((first_max p).1 i).trans
    (hk.le.trans ((first_max q).1 k)))
  have h₁ := (first_max p).2 j fun a =>
    ((first_max p).1 a).trans (hk.le.trans (((first_max q).1 k).trans hj.le))
  have h₂ := (first_max q).2 k fun a =>
    ((first_max q).1 a).trans (hj.le.trans (((first_max p).1 j).trans hk.le))
  omega

local instance {m n : ℕ} (v : Fin m → Fin n) : CoeDep (Fin m → Fin n) v (Fin m → ℤ) :=
  ⟨fun i => (v[i] : ℤ)⟩

/-- Each causal window ends at the diagonal. Left padding by negative infinity
preserves the first maximizing key, whose local offset is measured from the
last column of the window. -/
@[path]
private lemma main
  [NeZero (n : ℕ)] [NeZero (l : ℕ)]
-- given
  (h_l : l ≤ n)
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (l - 1 + (n + 1 - l) = n) := ⟨by have := NeZero.pos l; omega⟩
  have : ∀ i : Fin (l - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i.val + 1 : ℕ) : ℤ), 1⟩ n = i + 1) := by
    intro i
    refine ⟨?_⟩
    rw [List.LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (l - 1), Fact (l - i - 1 + (i + 1) = l) := fun i => ⟨by omega⟩
  have : ∀ i : Fin (n + 1 - l), Fact (Slice.length ⟨(i.val : ℤ), ((i.val + l : ℕ) : ℤ), 1⟩ n = l) := by
    intro i
    refine ⟨?_⟩
    rw [List.LengthSlice.eq.SubMin]
    omega
  let z : ℝ* ^ [n, l] :=
    (Matrix.vstack
      ([i < l - 1] (-∞ * (1 : Fin (l - i - 1) → ℝ*) ++ (((A : ℝ* ^ [n, n])[(i : ℕ)]'(lt_of_lt_of_le (by omega : (i : ℕ) < l) h_l))[:(i + 1 : ℕ)] : Fin (i + 1) → ℝ*) : Fin l → ℝ*))
      ([i < n + 1 - l] (((A : ℝ* ^ [n, n])[(i : ℕ) + l - 1]'(by have := NeZero.pos l; omega))[i:(i + l : ℕ)] : Fin l → ℝ*)) :
      ℝ* ^ [n, l]) - ([i < n] ((1 : Fin l → ℝ*) * (A[i, (i + 1 - l : ℕ):i + 1].exp.sum.log : ℝ*)) : ℝ* ^ [n, l])
  (((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax.argmax : Fin n → ℤ) - [i < n] (i : ℤ) =
    (z.argmax : Fin n → ℤ) + 1 - (l : ℤ) := by
-- proof
  intro hrows hp ha hw z
  funext i
  let s := ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞) i
  let b (k : Fin l) : ℝ* :=
    if h : l ≤ i.val + 1 + k.val then
      ↑(A[i][i.val + 1 + k.val - l]'(by omega))
    else -∞
  have hl := NeZero.pos l
  have hs (j : Fin n) : s j =
      if i.val + 1 ≤ j.val + l ∧ j.val ≤ i.val then ↑(A i j) else ↑(A i j) - ∞ := by
    simp only [s, Matrix.add_apply, Matrix.mul_scalar_apply, Matrix.sub_apply,
      Matrix.band_part, Matrix.of_apply, Nat.cast_one, one_dvd, and_true]
    split <;> split <;> first | omega | simp [_root_.sub_eq_add_neg]
  have hd : s i = ↑(A i i) := by rw [hs, ite_eq_left (by omega)]
  have entry (k : Fin l) :
    z i k = b k - (A[i, (i + 1 - l : ℕ):i + 1].exp.sum.log : ℝ*) := by
    unfold z
    rw [Matrix.sub_apply, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows.out]
    congr 1
    ·
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      split
      all_goals
        simp only [GetElem.getElem, b]
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
      all_goals try rw [Vector.GetAppend.eq.Ite_Get.fun]
      all_goals try simp only [Fin.val_cast]
      all_goals try split_ifs
      all_goals try omega
      all_goals try rw [Vector.GetCast.eq.Get.of.Eq.fun]
      all_goals try erw [Vector.GetGet_Slice.eq.Get_Add.fun (a := 0) (b := i.val + 1)]
      all_goals try rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      all_goals try exact mul_one (-∞ : ℝ*)
      all_goals try rw [← Nat.cast_zero (R := ℤ)]
      all_goals try rw [List.LengthSlice.eq.SubMin]
      all_goals try omega
      all_goals
        try simp only [Matrix.of_apply, Fin.val_cast]
        congr 2 <;> apply Fin.ext <;> simp <;> omega
    · exact one_mul (A[i, (i + 1 - l : ℕ):i + 1].exp.sum.log : ℝ*)
  have hz : (z i).finArgmax = b.finArgmax := by
    apply same_order
    intro j k
    change z i j ≤ z i k ↔ b j ≤ b k
    rw [entry, entry, sub_le_sub_iff_right]
  change (s.softmax.finArgmax.val : ℤ) - i.val = ((z i).finArgmax.val : ℤ) + 1 - l
  rw [argmax_softmax, hz]
  have match_entry (j : Fin n) (k : Fin l) (h : j.val + l = i.val + 1 + k.val) :
    s j = b k := by
    rw [hs, ite_eq_left (by omega)]
    simp only [b, dite_eq_left (show l ≤ i.val + 1 + k.val by omega)]
    congr 2
    apply Fin.ext
    simp
    omega
  apply argmax_shift (p := s) (q := b) (i := i)
  ·
    intro j hj
    change s i ≤ s j at hj
    rw [hd, hs] at hj
    split at hj
    · exact ⟨⟨j.val + l - (i.val + 1), by omega⟩, match_entry _ _ (by simp; omega), by simp; omega⟩
    ·
      have h := coe_lt_omega (A i j - A i i)
      rw [coe_sub] at h
      exact False.elim (not_lt_of_ge hj (sub_lt_comm.mp h))
  ·
    intro k hk
    if h : l ≤ i.val + 1 + k.val then
      exact ⟨⟨i.val + 1 + k.val - l, by omega⟩, (match_entry _ _ (by simp; omega)).symm, by simp; omega⟩
    else
      change s i ≤ b k at hk
      simp only [hd, b, dite_eq_right h] at hk
      have h' := coe_lt_omega (-A i i)
      rw [coe_neg] at h'
      exact False.elim (not_lt_of_ge hk (neg_lt.mp h'))


-- created on 2021-12-16
-- updated on 2026-12-21
