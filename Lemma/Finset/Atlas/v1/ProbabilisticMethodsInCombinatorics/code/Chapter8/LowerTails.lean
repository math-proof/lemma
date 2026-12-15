module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProbabilisticMethodsInCombinatorics.code.Janson.Part2
public import Notation.Algebra.Power
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.dupNamespace false
open Real Janson


public abbrev Janson.JansonSetup.mu_nonneg
  {J : JansonSetup} :
-- imply
  0 ≤ J.mu :=
-- proof
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun j _ => J.prob_nonneg j

public abbrev Janson.JansonSetup.delta_nonneg
  {J : JansonSetup} :
-- imply
  0 ≤ J.delta := by
-- proof
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact Finset.prod_nonneg fun l _ => J.prob_nonneg l
  · exact le_refl 0

public abbrev Janson.JansonSetup.probSubset_nonneg
  {J : JansonSetup}
  {T : Finset (Fin J.N)} :
-- imply
  0 ≤ J.probSubset T := by
-- proof
  unfold JansonSetup.probSubset
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun i _ => J.prob_nonneg i)
  · exact Finset.prod_nonneg (fun i _ => by linarith [J.prob_le_one i])

public abbrev Janson.JansonSetup.sum_probSubset_eq_one
  {J : JansonSetup} :
-- imply
  ∑ T ∈ Finset.powerset Finset.univ, J.probSubset T = 1 := by
-- proof
  unfold JansonSetup.probSubset
  have key := Finset.prod_add (fun i : Fin J.N => J.prob i) (fun i : Fin J.N => 1 - J.prob i)
    (Finset.univ : Finset (Fin J.N))
  simp only [add_sub_cancel] at key
  simpa only [Finset.prod_const_one] using key.symm

public abbrev JansonInequality.JansonInequality.one_sub_exp_neg_le
  {l : ℝ}
-- given
  (_ : 0 ≤ l) :
-- imply
  1 - Real.exp (-l) ≤ l := by
-- proof
  linarith [Real.add_one_le_exp (-l)]

public abbrev JansonInequality.JansonInequality.one_sub_exp_neg_nonneg
  {l : ℝ}
-- given
  (hl : 0 ≤ l) :
-- imply
  0 ≤ 1 - Real.exp (-l) := by
-- proof
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl)]

public abbrev JansonInequality.JansonInequality.le_one_sub_exp_neg
  {l : ℝ}
-- given
  (hl : 0 ≤ l) :
-- imply
  l - l² / 2 ≤ 1 - Real.exp (-l) := by
-- proof
  suffices h : Real.exp (-l) ≤ 1 - l + l² / 2 by linarith
  have hquad : 1 + l + l² / 2 ≤ Real.exp l := Real.quadratic_le_exp_of_nonneg hl
  rw [Real.exp_neg]
  have hpos : 0 < 1 + l + l² / 2 := by positivity
  have hinv_le : (Real.exp l)⁻¹ ≤ (1 + l + l² / 2)⁻¹ := inv_anti₀ hpos hquad
  have hrhs_pos : 0 < 1 - l + l² / 2 := by nlinarith [sq_nonneg l]
  have hfinal : (1 + l + l² / 2)⁻¹ ≤ 1 - l + l² / 2 := by
    rw [inv_le_comm₀ hpos hrhs_pos]
    calc
      _ = 1 / (1 - l + l² / 2) := (one_div _).symm
      _ ≤ (1 + l + l² / 2) := by
        rw [div_le_iff₀ hrhs_pos]
        nlinarith [sq_nonneg (l²)]
  linarith

public abbrev JansonInequality.JansonInequality.optimal_lambda_value
  {mu Delta t : ℝ}
-- given
  (hpos : 0 < mu + Delta) :
-- imply
  -(t / (mu + Delta)) * t + (t / (mu + Delta))² * (mu + Delta) / 2 = -(t² / (2 * (mu + Delta))) := by
-- proof
  field_simp
  ring

public abbrev JansonInequality.JansonInequality.janson_III_prob_le_one
  {J : JansonSetup}
  {t : ℝ} :
-- imply
  J.probLowerTail t ≤ 1 := by
-- proof
  suffices h : J.probLowerTail t ≤ ∑ T ∈ Finset.powerset Finset.univ, J.probSubset T by
    linarith [J.sum_probSubset_eq_one]
  unfold JansonSetup.probLowerTail
  apply Finset.sum_le_sum
  intro T _
  split_ifs
  · exact le_refl _
  · exact J.probSubset_nonneg (T := T)

/--
[JansonSetup.mu_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter8/LowerTails.lean)
-/
@[path]
private lemma main
  {J : JansonSetup} :
-- imply
  J.mu ≥ 0 :=
-- proof
  Janson.JansonSetup.mu_nonneg (J := J)

/--
[JansonSetup.delta_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter8/LowerTails.lean)
-/
@[path]
private lemma delta_nonneg_path
  {J : JansonSetup} :
-- imply
  J.delta ≥ 0 :=
-- proof
  Janson.JansonSetup.delta_nonneg (J := J)

/--
[JansonSetup.probSubset_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter8/LowerTails.lean)
-/
@[path]
private lemma probSubset_nonneg_path
  {J : JansonSetup}
  {T : Finset (Fin J.N)} :
-- imply
  J.probSubset T ≥ 0 :=
-- proof
  Janson.JansonSetup.probSubset_nonneg (J := J) (T := T)

/--
[JansonSetup.sum_probSubset_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter8/LowerTails.lean)
-/
@[path]
private lemma sum_probSubset_eq_one_path
  {J : JansonSetup} :
-- imply
  ∑ T ∈ Finset.powerset Finset.univ, J.probSubset T = 1 :=
-- proof
  Janson.JansonSetup.sum_probSubset_eq_one (J := J)

/--
[one_sub_exp_neg_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter8/LowerTails.lean)
-/
@[path]
private lemma one_sub_exp_neg_le_path
  {l : ℝ} :
-- imply
  1 - Real.exp (-l) ≤ l := by
-- proof
  linarith [Real.add_one_le_exp (-l)]

/--
[one_sub_exp_neg_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter8/LowerTails.lean)
-/
@[path]
private lemma one_sub_exp_neg_nonneg_path
  {l : ℝ}
-- given
  (h : l ≥ 0) :
-- imply
  1 - Real.exp (-l) ≥ 0 :=
-- proof
  JansonInequality.JansonInequality.one_sub_exp_neg_nonneg h

/--
[le_one_sub_exp_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter8/LowerTails.lean)
-/
@[path]
private lemma le_one_sub_exp_neg_path
  {l : ℝ}
-- given
  (h : l ≥ 0) :
-- imply
  l - l² / 2 ≤ 1 - Real.exp (-l) :=
-- proof
  JansonInequality.JansonInequality.le_one_sub_exp_neg h

/--
[optimal_lambda_value](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter8/LowerTails.lean)
-/
@[path]
private lemma optimal_lambda_value_path
  {μ Δ t : ℝ}
-- given
  (h : 0 < μ + Δ) :
-- imply
  -(t / (μ + Δ)) * t + (t / (μ + Δ))² * (μ + Δ) / 2 = -(t² / (2 * (μ + Δ))) :=
-- proof
  JansonInequality.JansonInequality.optimal_lambda_value (mu := μ) (Delta := Δ) (t := t) h

/--
[janson_III_prob_le_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter8/LowerTails.lean)
-/
@[path]
private lemma janson_III_prob_le_one_path
  {J : JansonSetup}
  {t : ℝ} :
-- imply
  J.probLowerTail t ≤ 1 :=
-- proof
  JansonInequality.JansonInequality.janson_III_prob_le_one (J := J) (t := t)


-- created on 2026-10-23
-- updated on 2026-12-15
