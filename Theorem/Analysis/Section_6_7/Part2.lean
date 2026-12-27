module
public import Mathlib
public import Theorem.Analysis.Section_5_epilogue.Part5
public import Theorem.Analysis.Section_6_6
public import Abbrev.Analysis.Section_6_7


public section

/-!
# Analysis I, Section 6.7: Real exponentiation, part II

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Real exponentiation.

Because the Chapter 5 reals have been deprecated in favor of the Mathlib reals, and Mathlib real
exponentiation is defined without first going through rational exponentiation, we will adopt a
somewhat awkward compromise, in that we will initially accept the Mathlib exponentiation operation
(with all its API) when the exponent is a rational, and use this to define a notion of real
exponentiation which in the epilogue to this chapter we will show is identical to the Mathlib operation.
-/
namespace Chapter6

open Sequence Real

private lemma ratPow_limit {x α : ℝ} (hx : x > 0) {q : ℕ → ℚ}
    (hq : ((fun n ↦ (q n : ℝ)) : Sequence).TendsTo α) :
    ((fun n ↦ x ^ (q n : ℝ)) : Sequence).TendsTo (x ^ α) := by
  rw [Sequence.tendsTo_iff] at hq ⊢
  intro ε hε
  have hc : ContinuousAt (fun t : ℝ => x ^ t) α :=
    (Real.continuous_const_rpow hx.ne').continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨N, hn⟩ := hq (δ / 2) (half_pos hδ)
  refine ⟨max N 0, fun n h => ?_⟩
  have h0 := (max_le_iff.mp h).2
  have he := hn n (max_le_iff.mp h).1
  change |(if n ≥ 0 then (q n.toNat : ℝ) else 0) - α| ≤ δ / 2 at he
  change |(if n ≥ 0 then x ^ (q n.toNat : ℝ) else 0) - x ^ α| ≤ ε
  simp only [h0, ↓reduceIte] at he ⊢
  simpa only [Real.dist_eq] using (hd (x := (q n.toNat : ℝ))
    (by rw [Real.dist_eq]; exact he.trans_lt (half_lt_self hδ))).le

private lemma rpow_eq_pow {x : ℝ} (hx : x > 0) (α : ℝ) : Real.rpow x α = x ^ α :=
  (Sequence.lim_eq.mp (ratPow_limit hx (Real.eq_lim_of_rat α).choose_spec)).2

lemma Real.rpow_eq_lim_ratPow {x α:ℝ} (hx: x > 0) {q: ℕ → ℚ}
 (hq: ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α) :
 rpow x α = lim ((fun n ↦ x^(q n:ℝ)):Sequence) :=
   (rpow_eq_pow hx α).trans (Sequence.lim_eq.mp (ratPow_limit hx hq)).2.symm

lemma Real.ratPow_tendsto_rpow {x α:ℝ} (hx: x > 0) {q: ℕ → ℚ}
 (hq: ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α) :
 ((fun n ↦ x^(q n:ℝ)):Sequence).TendsTo (rpow x α) := by
  rw [rpow_eq_pow hx]
  exact ratPow_limit hx hq

lemma Real.rpow_of_rat_eq_ratPow {x:ℝ} (hx: x > 0) {q: ℚ} :
  rpow x (q:ℝ) = x^(q:ℝ) := by
  exact rpow_eq_pow hx _

/-- Proposition 6.7.3(b) -/
theorem Real.ratPow_add {x:ℝ} (hx: x > 0) (q r:ℝ) : rpow x (q+r) = rpow x q * rpow x r := by
  simp only [rpow_eq_pow hx, Real.rpow_add hx]

end Chapter6
