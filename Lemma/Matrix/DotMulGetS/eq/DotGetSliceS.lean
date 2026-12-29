import Lemma.Matrix.BandPart.eq.Stack_IteAnd_And_Dvd_AddSub
import Initialize.Tactic.Attr.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Syntax.Term.Pow_Prod
open Matrix


private lemma band_iff
  {n l u : ℕ} [NeZero (l : ℕ)] [NeZero (u : ℕ)]
-- given
  (i j : Fin n) :
-- imply
  (-(((l - 1 : ℕ) : ℤ)) ≤ (j : ℤ) - (i : ℤ) ∧
      (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ)) ↔
    (↑i + 1 - l ≤ (j : ℕ) ∧ (j : ℕ) < ↑i + u) := by
-- proof
  have hl : 0 < l := NeZero.pos l
  have hu : 0 < u := NeZero.pos u
  have hlu : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  have huu : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
  rw [hlu, huu]
  obtain hli | hli := le_or_gt l (↑i + 1)
  ·
    have hβ : ((↑i + 1 - l : ℕ) : ℤ) = (i : ℤ) + 1 - (l : ℤ) := by
      rw [Nat.cast_sub hli]
      push_cast
      ring
    constructor
    ·
      rintro ⟨h1, h2⟩
      constructor
      · omega
      · omega
    ·
      rintro ⟨h1, h2⟩
      constructor <;> omega
  ·
    have hβ0 : ↑i + 1 - l = 0 := by omega
    constructor
    ·
      rintro ⟨h1, h2⟩
      constructor
      ·
        rw [hβ0]
        omega
      · omega
    ·
      rintro ⟨h1, h2⟩
      constructor
      ·
        rw [hβ0] at h1
        omega
      · omega

/--
Restricting a row of the all-ones band to its window and contracting with the values is the same
as contracting the corresponding row and value slices:

\[
\bigl(A_i \odot (\mathbf{1}_{n\times n})_{\mathrm{band\_part}(l-1,u-1)}\bigr)\,V
=A_{i,\,[i+1-l,\,i+u]}\,V_{[i+1-l,\,i+u]}.
\]
-/
@[path]
private lemma main
  [Semiring α]
  {n k l u : ℕ} [NeZero (l : ℕ)] [NeZero (u : ℕ)]
-- given
  (A : α ^ (n × n))
  (V : α ^ (n × k))
  (i : Fin n) :
-- imply
  let Ξ := (Matrix.of fun (_ : Fin n) (_ : Fin n) => (1 : α)).band_part (l - 1) (u - 1)
  Matrix.vecMul (fun j => A i j * Ξ i j) V =
    fun a => ∑ t : Fin (min (↑i + u) n - (↑i + 1 - l)),
      A i ⟨↑i + 1 - l + ↑t, by omega⟩ * V ⟨↑i + 1 - l + ↑t, by omega⟩ a := by
-- proof
  intro Ξ
  ext a
  simp only [Matrix.vecMul, dotProduct]
  let β : ℕ := ↑i + 1 - l
  let ζ : ℕ := ↑i + u
  let row : ℕ → α := fun j => if h : j < n then A i ⟨j, h⟩ * V ⟨j, h⟩ a else 0
  have hΞ (j : Fin n) : Ξ i j = if β ≤ (j : ℕ) ∧ (j : ℕ) < ζ then (1 : α) else 0 := by
    simp only [Ξ, β, ζ, BandPart.eq.Stack_IteAnd_And_Dvd_AddSub, Matrix.of_apply, Nat.cast_one, one_dvd, and_true]
    rw [if_congr (band_iff i j) rfl rfl]
  have hstep (j : Fin n) : A i j * Ξ i j * V j a = if β ≤ (j : ℕ) ∧ (j : ℕ) < ζ then row (j : ℕ) else 0 := by
    rw [hΞ j]
    split_ifs <;> simp [row]
  have hLHS : ∑ j : Fin n, A i j * Ξ i j * V j a = Finset.sum (Finset.range n) (fun j => if β ≤ j ∧ j < ζ then row j else 0) := by
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun j => if β ≤ j ∧ j < ζ then row j else 0) n]
  have hcut : Finset.sum (Finset.range n) (fun j => if β ≤ j ∧ j < ζ then row j else 0) = Finset.sum (Finset.range (min ζ n)) (fun j => if β ≤ j ∧ j < ζ then row j else 0) := by
    refine (Finset.sum_subset (Finset.range_subset_range.mpr (min_le_right _ _)) ?_).symm
    intro j hj hjn
    simp only [Finset.mem_range] at hj hjn
    have hjζ : ζ ≤ j := by
      have := min_le_left ζ n
      omega
    simp [not_lt.mpr hjζ]
  have hwin : Finset.sum (Finset.range (min ζ n)) (fun j => if β ≤ j ∧ j < ζ then row j else 0) = Finset.sum (Finset.range (min ζ n)) (fun j => if β ≤ j then row j else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have : j < ζ := lt_of_lt_of_le hj (min_le_left _ _)
    simp [this]
  have hIco : Finset.sum (Finset.range (min ζ n)) (fun j => if β ≤ j then row j else 0) = Finset.sum (Finset.Ico β (min ζ n)) row := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hshift : Finset.sum (Finset.Ico β (min ζ n)) row = Finset.sum (Finset.range (min ζ n - β)) (fun t => row (β + t)) :=
    Finset.sum_Ico_eq_sum_range row β (min ζ n)
  have hfin : Finset.sum (Finset.range (min ζ n - β)) (fun t => row (β + t)) = ∑ t : Fin (min ζ n - β), row (β + ↑t) := by
    rw [Fin.sum_univ_eq_sum_range (fun t => row (β + t))]
  rw [hLHS, hcut, hwin, hIco, hshift, hfin]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [row, β, ζ]
  rw [dite_eq_left (by omega)]


-- created on 2026-11-29
-- updated on 2026-12-25
