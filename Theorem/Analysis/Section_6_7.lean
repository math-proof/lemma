module
public import Mathlib
public import Theorem.Analysis.Section_5_epilogue.Part5
public import Theorem.Analysis.Section_6_6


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

theorem Real.eq_lim_of_rat (α:ℝ) : ∃ q: ℕ → ℚ, ((fun n ↦ (q n:ℝ)):Sequence).TendsTo α := by
  have approx (n : ℕ) : ∃ q : ℚ, α < q ∧ (q : ℝ) < α + 1 / (n + 1 : ℝ) :=
    exists_rat_btwn (lt_add_of_pos_right α (by positivity) : α < α + 1 / (n + 1 : ℝ))
  choose q hq using approx
  refine ⟨q, (Sequence.tendsTo_iff _ _).mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨(N : ℤ), ?_⟩
  intro n hn
  have hn0 : n ≥ 0 := by omega
  change |(if n ≥ 0 then (q n.toNat : ℝ) else 0) - α| ≤ ε
  simp only [hn0, ↓reduceIte]
  rw [abs_of_pos (sub_pos.mpr (hq n.toNat).1)]
  exact le_trans (sub_lt_iff_lt_add'.mpr (hq n.toNat).2).le
    ((one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast (show N ≤ n.toNat by omega)) _)).trans hN.le)

end Chapter6
