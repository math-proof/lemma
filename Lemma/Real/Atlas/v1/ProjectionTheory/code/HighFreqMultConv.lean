module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProjectionTheory.code.HighFreqMultConv
open Finset Complex BigOperators HighFreqMultConv


/--
[sum_div_left_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/HighFreqMultConv.lean)
-/
@[path]
private lemma main
  {q : ℕ} [NeZero (q : ℕ)]
  {g : (ZMod q)ˣ → ℂ}
  {a : (ZMod q)ˣ} :
-- imply
  ∑ b : (ZMod q)ˣ, g (a / b) = ∑ b : (ZMod q)ˣ, g b :=
-- proof
  Fintype.sum_equiv (Equiv.divLeft a) _ _ (fun _ => rfl)

/--
[sum_div_right_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/HighFreqMultConv.lean)
-/
@[path]
private lemma sum_div_right_aux
  {q : ℕ} [NeZero (q : ℕ)]
  {g : (ZMod q)ˣ → ℂ}
  {x : (ZMod q)ˣ} :
-- imply
  ∑ i : (ZMod q)ˣ, g (i / x) = ∑ i : (ZMod q)ˣ, g i :=
-- proof
  Fintype.sum_equiv (Equiv.divRight x) _ _ (fun _ => rfl)

/--
[highFreq_mulConvUnits](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/HighFreqMultConv.lean)
-/
@[path]
private lemma high_freq_mul_conv_units_aux
  {q : ℕ} [Fact (Nat.Prime q)] [NeZero (q : ℕ)]
  {f g : (ZMod q)ˣ → ℂ} :
-- imply
  highFreqUnits q (mulConvUnits q f g) = mulConvUnits q (highFreqUnits q f) (highFreqUnits q g) := by
-- proof
  funext a
  simp only [highFreqUnits, mulConvUnits]
  have hn : (Fintype.card (ZMod q)ˣ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hga : ∑ b : (ZMod q)ˣ, g (a / b) = ∑ b : (ZMod q)ˣ, g b :=
    main (g := g) (a := a)
  have hconv : (∑ c : (ZMod q)ˣ, ∑ b : (ZMod q)ˣ, f b * g (c / b)) =
    (∑ b : (ZMod q)ˣ, f b) * (∑ b : (ZMod q)ˣ, g b) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_div_right_aux]
    rw [← Finset.sum_mul]
  rw [hconv]
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, hga, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [← Finset.sum_mul]
  field_simp
  ring


-- created on 2026-10-23
-- updated on 2026-12-05
