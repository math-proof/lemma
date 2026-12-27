module
public import Mathlib
public import Theorem.Analysis.Section_6_5
public import Abbrev.Analysis.Section_6_6


public section

/-!
# Analysis I, Section 6.6: Subsequences

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Definition of a subsequence.
-/
namespace Chapter6

/-- Theorem 6.6.8 (Bolzano-Weierstrass theorem) -/
theorem Sequence.convergent_of_subseq_of_bounded {a:ℕ→ ℝ} (ha: (a:Sequence).IsBounded) :
    ∃ b:ℕ → ℝ, Sequence.subseq a b ∧ (b:Sequence).Convergent := by
  obtain ⟨M, _, hM⟩ := ha
  have hb : ∀ n, a n ∈ Set.Icc (-M) M := by
    intro n
    apply abs_le.mp
    simpa using hM n
  obtain ⟨L, _, φ, hφ, hL⟩ := isCompact_Icc.tendsto_subseq hb
  refine ⟨a ∘ φ, ⟨φ, hφ, fun _ => rfl⟩, L, ?_⟩
  rw [tendsTo_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL ε hε
  use N
  intro n hn
  have hpos : n ≥ 0 := by omega
  rw [ge_iff_le, ← Int.le_toNat hpos] at hn
  simpa [hpos, Real.dist_eq] using (hN n.toNat hn).le

end Chapter6
