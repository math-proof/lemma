import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.Analysis.Ramanujan.Part1Ch7Entry8Bernoullibound
open scoped Nat Real BigOperators Interval Polynomial ContDiff
open Asymptotics Filter Finset Complex Topology MeasureTheory
open MathlibExt.Analysis.Ramanujan.Part1Ch7
open Entry8Bernoullibound


/--
[chapter7IntegerPhi_eq_eval₂](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7Entry8Bernoullibound.lean)
-/
@[path]
private lemma chapter7IntegerPhi_eq_eval₂ (r : ℕ) (x : ℂ) :
  chapter7IntegerPhi r x =
    ((Polynomial.bernoulli (r + 1)).eval₂ (algebraMap ℚ ℂ) (x + 1) -
      (Polynomial.bernoulli (r + 1)).eval₂ (algebraMap ℚ ℂ) 1) / (r + 1 : ℂ) := by
  simp only [chapter7IntegerPhi, chapter7BernoulliPolynomial, Polynomial.eval_map]

/--
[eval₂_bernoulli_one_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7Entry8Bernoullibound.lean)
`B_{r+1}(y+1) = B_{r+1}(y) + (r+1) * y^r`.
-/
@[path]
private lemma eval₂_bernoulli_one_add (r : ℕ) (y : ℂ) :
  (Polynomial.bernoulli (r + 1)).eval₂ (algebraMap ℚ ℂ) (y + 1) =
    (Polynomial.bernoulli (r + 1)).eval₂ (algebraMap ℚ ℂ) y + ((r : ℂ) + 1) * y ^ r := by
  simp only [← Polynomial.eval_map]
  have h := Polynomial.bernoulli_comp_one_add_X (r + 1)
  rw [nsmul_eq_mul] at h
  have hC := congrArg (Polynomial.map (algebraMap ℚ ℂ)) h
  rw [Polynomial.map_comp] at hC
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_X, Polynomial.map_natCast, Polynomial.map_pow] at hC
  have e := congrArg (Polynomial.eval y) hC
  rw [Polynomial.eval_comp] at e
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_natCast] at e
  rw [Nat.add_sub_cancel] at e
  have hcast : ((r + 1 : ℕ) : ℂ) = (r : ℂ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  rwa [hcast, add_comm (1 : ℂ) y] at e

/--
[ramanujan_part1_ch7_entry8_bernoullibound](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7Entry8Bernoullibound.lean)
-/
@[path]
private lemma ramanujan_part1_ch7_entry8_bernoullibound
  {r : ℕ}
  {x : ℂ}
-- given
  (hr : 0 < r) :
-- imply
  chapter7IntegerPhi r x = chapter7Entry8BernoulliForm r x ∧
    chapter7IntegerPhi r x = chapter7Entry8ZetaForm r x ∧
    ∀ n : ℕ,
    chapter7IntegerPhi r n = ∑ k ∈ Icc 1 n, (k : ℂ) ^ r := by
-- proof
  sorry
private lemma chapter7Phi_eq_chapter7IntegerPhi
  {r : ℕ}
  {x : Chapter7PhiArgument}
-- given
  (hr : r ≠ 0) :
-- imply
  chapter7Phi r x = chapter7IntegerPhi r (x : ℝ) := by
-- proof
  obtain ⟨x, hx1, hx0⟩ := x
  have hB (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZeta y (-r) =
      -1 / (r + 1) * (Polynomial.bernoulli (r + 1)).eval₂ (algebraMap ℚ ℂ) (y : ℂ) := by
    rw [HurwitzZeta.hurwitzZeta_neg_nat hr hy, Polynomial.eval_map]
  have h1 := hB 1 ⟨zero_le_one, le_rfl⟩
  rw [AddCircle.coe_period, HurwitzZeta.hurwitzZeta_zero, Complex.ofReal_one] at h1
  have hr1 : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  unfold chapter7Phi
  rw [chapter7IntegerPhi_eq_eval₂, h1, hB (x + 1) ⟨by linarith, by linarith⟩]
  push_cast
  field_simp
  ring

/--
[ramanujan_part1_ch7_entry8_phi](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7Entry8Bernoullibound.lean)
-/
@[path]
private lemma ramanujan_part1_ch7_entry8_phi
  {r : ℕ}
  {x : Chapter7PhiArgument}
-- given
  (hr : 0 < r) :
-- imply
  chapter7Phi r x = chapter7Entry8BernoulliForm r (x : ℝ) ∧
    chapter7Phi r x = chapter7Entry8ZetaForm r (x : ℝ) := by
-- proof
  sorry


-- created on 2026-10-20
-- updated on 2026-10-26
