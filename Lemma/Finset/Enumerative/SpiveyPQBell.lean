import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Def.MetaMathlibExt.TacticMTacticElabUnit
open scoped BigOperators
open MetaMathlibExt


/--
[spivey_bracket_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SpiveyPQBell.lean)
-/
@[path]
private lemma spivey_bracket_add
  {p q : ℝ}
  {k j : ℕ}
-- given
  (h : p ≠ q) :
-- imply
  (p ^ (k + j) - q ^ (k + j)) / (p - q) =
    p ^ j * ((p ^ k - q ^ k) / (p - q)) + q ^ k * ((p ^ j - q ^ j) / (p - q)) := by
-- proof
  have : p - q ≠ 0 := sub_ne_zero.mpr h
  rw [pow_add, pow_add]
  field_simp
  ring

/--
[spivey_bracket_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SpiveyPQBell.lean)
-/
@[path]
private lemma spivey_bracket_pos
  [NeZero (k : ℕ)]
  {p q : ℝ}
-- given
  (h₀ : q > 0)
  (h₁ : q < p) :
-- imply
  0 < (p ^ k - q ^ k) / (p - q) :=
-- proof
  div_pos (sub_pos.mpr (pow_lt_pow_left₀ h₁ h₀.le (NeZero.ne k))) (sub_pos.mpr h₁)

set_option linter.unusedVariables false in
/--
[spivey_pq_bell](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/SpiveyPQBell.lean)
-/
@[path]
private lemma main
  :
-- imply
  ∀ (p q : ℝ) (hq0 : 0 < q) (hqp : q < p) (hp1 : p ≤ 1),
    let bracket (k : ℕ) : ℝ := (p ^ k - q ^ k) / (p - q)
    let rec S : ℕ → ℕ → ℝ
      | 0 => fun k => if k = 0 then 1 else 0
      | (n + 1) => fun k => if k = 0 then 0
        else p ^ (n + 1 - k) * q ^ (k - 1) * S n (k - 1) + bracket k * S n k
    let tildeS (n k : ℕ) : ℝ := p ^ Nat.choose k 2 * S n k
    let tildeB (n : ℕ) (x : ℝ) : ℝ :=
      ∑ k < n + 1, tildeS n k * x ^ k
    ∀ m n : ℕ,
      tildeB (n + m) 1
        = ∑ k < m + 1, ∑ j < n + 1,
          (Nat.choose n j : ℝ) * tildeS m k * bracket k ^ (n - j)
            * q ^ (j * k) * tildeB j (p ^ (n + m - j)) := by
-- proof
  intro p q hq0 hqp hp1 bracket tildeS tildeB m n
  have hpq : p ≠ q := ne_of_gt hqp
  have hbracket0 : bracket 0 = 0 := by simp [bracket]
  have hbracketAdd : ∀ k j, bracket (k + j) = p ^ j * bracket k + q ^ k * bracket j := by
    intro k j
    simpa [bracket] using spivey_bracket_add (k := k) (j := j) hpq
  have hbracket_ne : ∀ k, 0 < k → bracket k ≠ 0 := by
    intro k hk
    have : NeZero k := ⟨hk.ne'⟩
    simpa [bracket] using ne_of_gt (spivey_bracket_pos (k := k) hq0 hqp)
  dsimp only [tildeB, tildeS]
  simp only [Nat.Iio_eq_range]
  run_tac spivey_finish_public


-- created on 2026-10-20
-- updated on 2026-12-28
