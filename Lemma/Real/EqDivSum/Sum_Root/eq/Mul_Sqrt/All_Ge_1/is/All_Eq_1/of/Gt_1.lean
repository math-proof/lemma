import Lemma.Real.All_Eq_1.of.All_Ge_1.Sum_Root.eq.Mul_Root_2.EqDivSum.Gt_1
import Lemma.Finset.Sum.eq.Mul.of.All_Eq
import Lemma.Rat.Div.eq.One.of.Gt_0
import Lemma.Nat.LtCoeS.is.Lt
import Lemma.Nat.Gt.Gt.Gt
import Lemma.Nat.All_Eq.of.All_Eq.Eq
import Lemma.Nat.All_Eq.All_Eq.Lt
import Lemma.Nat.Eq.All_Eq.Lt
import Lemma.Nat.Ge.Eq
open Real Finset Nat Rat


@[path, mp]
private lemma main
  {n : ℕ}
-- given
  (h : n > 1)
  (x : ℕ → ℝ) :
-- imply
  ((∑ i ∈ range n, x i) / n = x n ∧ (∑ i ∈ range n, (x i) ^ (1 / (i + 2) : ℝ)) = n * (x n) ^ (1 / 2 : ℝ) ∧ ∀ i ∈ range n, x i ≥ 1) ↔ ∀ i ∈ range (n + 1), x i = 1 := by
-- proof
  have h_Gt_1 := GtCoeS.of.Gt (R := ℝ) h
  have h_pos : (n : ℝ) > 0 := Gt.Gt.Gt h_Gt_1 (by norm_num)
  constructor
  ·
    intro ⟨h₀, h₁, h₂⟩
    have h' := All_Eq_1.of.All_Ge_1.Sum_Root.eq.Mul_Root_2.EqDivSum.Gt_1 h h₀ h₁ h₂
    simp only [Finset.mem_range] at h' ⊢
    have := Sum.eq.Mul.of.All_Eq.range h'
    simp [Nat.Iio_eq_range] at this
    have := Div.of.Eq this n
    simp [Div.eq.One.of.Gt_0 h_pos] at this
    have h₀ := h₀.symm.trans this
    apply All_Eq.of.All_Eq.Eq.is_constant h₀ h'
  ·
    intro h'
    simp only [Finset.mem_range] at h'
    have h_Lt : n < n + 1 := by norm_num
    have h_All_Eq := All_Eq.All_Eq.Lt.is_constant h_Lt h'
    have h_Eq := Eq.All_Eq.Lt.is_constant h_Lt h'
    split_ands
    ·
      have := Sum.eq.Mul.of.All_Eq.range h_All_Eq
      simp [Nat.Iio_eq_range] at this
      have := Div.of.Eq this n
      simp [Div.eq.One.of.Gt_0 h_pos] at this
      apply this.trans h_Eq.symm
    ·
      rw [h_Eq]
      rw [Pow1.eq.One]
      simp only [← Finset.mem_range] at h_All_Eq
      let b := fun _ : ℕ => (1 : ℝ)
      let f := fun (x : ℝ) (i : ℕ) => x ^ (1 / (i + 2) : ℝ)
      have := All_Eq.All_Eq.bin (b := b) (f := f) h_All_Eq
      simp only [b, f] at this
      simp only [Pow1.eq.One] at this
      simp only [Finset.mem_range] at this
      simpa only [Nat.Iio_eq_range] using Sum.eq.Mul.of.All_Eq.range this
    ·
      have h_All : ∀ x : ℝ, x = 1 → x ≥ 1 := by
        intro i h_Eq
        apply Ge.Eq h_Eq
      exact fun i hi => h_All _ (h_All_Eq i (Finset.mem_range.mp hi))


-- created on 2025-04-26
-- updated on 2027-01-01
