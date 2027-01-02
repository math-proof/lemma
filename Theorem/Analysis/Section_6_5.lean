module
public import Mathlib
public import Abbrev.Analysis.Section_6_3
public import Theorem.Analysis.Section_6_4.Part2
public import Abbrev.Sequence.Prop.EReal
public import Instance.Analysis.Section_6_5


public section

/-!
# Analysis I, Section 6.5: Some standard limits

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Some standard limits, including limits of sequences of the form 1/n^α, x^n, and x^(1/n).

-/
namespace Chapter6

@[simp]
lemma Sequence.pow_eval {a:Sequence} {k: ℕ} {n: ℤ} (hn : n ≥ a.m): (a ^ k) n = a n ^ k := by
  change (inst_npow.npow k a).seq n = a n ^ k
  unfold inst_npow
  simp [hn]

@[simp]
lemma Sequence.pow_one (a:Sequence) : a^1 = a := by
  ext n
  · rfl
  · by_cases h : n ≥ a.m
    · have := pow_eval (a := a) (k := 1) h
      simpa using this
    · change (inst_npow.npow 1 a).seq n = a.seq n
      unfold inst_npow
      simp [h, a.vanish n (by grind)]

lemma Sequence.pow_succ (a:Sequence) (k:ℕ): a^(k+1) = a^k * a := by
  ext x
  . symm; exact Int.min_self a.m
  . simp only [mul_eval]
    by_cases h: x ≥ a.m
    · simp [pow_eval h]
      rfl
    · rw [a.vanish x (by grind), mul_zero]
      exact vanish _ _ (by simp at h; exact h)

/-- Corollary 6.5.1 -/
theorem Sequence.lim_of_power_decay {k:ℕ} :
    ((fun (n:ℕ) ↦ 1/((n:ℝ)+1)^(1/(k+1:ℝ))):Sequence).TendsTo 0 := by
  have h : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (1 / (k + 1 : ℝ)))
      Filter.atTop (nhds 0) := by
    simp only [one_div]
    exact Filter.Tendsto.inv_tendsto_atTop
      ((tendsto_rpow_atTop (by positivity)).comp
        (Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
  rw [Metric.tendsto_atTop] at h
  rw [tendsTo_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  use N
  intro n hn
  have hpos : n ≥ 0 := by omega
  rw [ge_iff_le, ← Int.le_toNat hpos] at hn
  simpa [hpos, Real.dist_eq] using (hN n.toNat hn).le

end Chapter6
