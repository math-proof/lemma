module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TheoryOfComputation.code.Probabilistic.Part5
open Probabilistic TuringMachine BranchingPrograms
open TuringMachine
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[polynomial_roots_le_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma main
  [Field F]
  {p : F[X]}
-- given
  (hp : p ≠ 0) :
-- imply
  (Multiset.card (p.roots) : WithBot ℕ) ≤ p.degree :=
-- proof
  Polynomial.card_roots hp


/--
[polynomial_roots_le_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev Probabilistic.polynomial_roots_le_degree := @_root_.main


/--
[distinct_poly_agree_le_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma distinct_poly_agree_le_degree_path
  [Field F]
  {p₁ p₂ : F[X]}
  {d : ℕ}
-- given
  (hd₁ : p₁.natDegree ≤ d)
  (hd₂ : p₂.natDegree ≤ d)
  (_hne : p₁ ≠ p₂) :
-- imply
  Multiset.card (p₁ - p₂).roots ≤ d :=
-- proof
  calc Multiset.card (p₁ - p₂).roots
    ≤ (p₁ - p₂).natDegree := Polynomial.card_roots' _
    _ ≤ max p₁.natDegree p₂.natDegree := Polynomial.natDegree_sub_le p₁ p₂
    _ ≤ d := max_le hd₁ hd₂


/--
[distinct_poly_agree_le_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev Probabilistic.distinct_poly_agree_le_degree := @_root_.distinct_poly_agree_le_degree_path


/--
[poly_root_count_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma poly_root_count_le_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {p : F[X]}
  {d : ℕ}
-- given
  (hp : p ≠ 0)
  (hd : p.natDegree ≤ d) :
-- imply
  (Finset.univ.filter (fun r : F => Polynomial.IsRoot p r)).card ≤ d := by
-- proof
  calc (Finset.univ.filter (fun r : F => Polynomial.IsRoot p r)).card
    ≤ p.roots.toFinset.card := by
      apply Finset.card_le_card
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Multiset.mem_toFinset]
      exact (Polynomial.mem_roots hp).mpr hr
    _ ≤ p.roots.card := p.roots.toFinset_card_le
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ d := hd


/--
[poly_root_count_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev Probabilistic.poly_root_count_le := @_root_.poly_root_count_le_path


/--
[poly_root_prob_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma poly_root_prob_le_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {p : F[X]}
  {d : ℕ}
-- given
  (hp : p ≠ 0)
  (hd : p.natDegree ≤ d) :
-- imply
  ((Finset.univ.filter (fun r : F => Polynomial.IsRoot p r)).card : ℚ) / Fintype.card F ≤ (d : ℚ) / Fintype.card F := by
-- proof
  apply div_le_div_of_nonneg_right _ (Nat.cast_pos.mpr Fintype.card_pos).le
  exact_mod_cast poly_root_count_le_path p hp d hd


/--
[poly_root_prob_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev Probabilistic.poly_root_prob_le := @_root_.poly_root_prob_le_path


/--
[schwartz_zippel_book](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma schwartz_zippel_book_path
  [Field F]
  [Fintype F]
  [DecidableEq F]
  {m : ℕ}
  {p : MvPolynomial (Fin m) F}
  {d : ℕ}
-- given
  (hp : p ≠ 0)
  (hd : ∀ i : Fin m, p.degreeOf i ≤ d) :
-- imply
  (#{r ∈ (univ : Finset (Fin m → F)) | MvPolynomial.eval r p = 0} : NNRat) / ((Fintype.card F : NNRat) ^ m) ≤ (d * m : NNRat) / (Fintype.card F : NNRat) := by
-- proof
  rw [show (univ : Finset (Fin m → F)) = piFinset fun _ => (univ : Finset F) from
    piFinset_univ.symm]
  have h := MvPolynomial.schwartz_zippel_sum_degreeOf hp (fun _ => (Finset.univ : Finset F))
  simp only [Finset.card_univ] at h
  calc (#{f ∈ piFinset fun _ => Finset.univ | (MvPolynomial.eval f) p = 0} : NNRat) /
    ((Fintype.card F : NNRat) ^ m)
    = (#{f ∈ piFinset fun _ => Finset.univ | (MvPolynomial.eval f) p = 0} : NNRat) /
      (∏ _ : Fin m, (Fintype.card F : NNRat)) := by simp
    _ ≤ ∑ i : Fin m, ((p.degreeOf i : NNRat) / (Fintype.card F : NNRat)) := h
    _ ≤ ∑ _ : Fin m, ((d : NNRat) / (Fintype.card F : NNRat)) := by
      apply Finset.sum_le_sum
      intro i _
      gcongr
      exact Nat.cast_le.mpr (hd i)
    _ = (d * m : NNRat) / (Fintype.card F : NNRat) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
open TuringMachine


/--
[schwartz_zippel_book](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev Probabilistic.schwartz_zippel_book := @_root_.schwartz_zippel_book_path


/--
[decidesWithError_mono](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma decidesWithError_mono_path
  {Q : Type}
  [DecidableEq Q]
  {Γ : Type}
  [DecidableEq Γ]
  {M : PTM Q Γ}
  {A : Set (List Γ)}
  {ε₁ ε₂ : ℚ}
  {t : ℕ → ℕ}
-- given
  (hle : ε₁ ≤ ε₂)
  (hε₂ : 0 ≤ ε₂)
  (hDec : M.decidesWithError A ε₁ t) :
-- imply
  M.decidesWithError A ε₂ t :=
-- proof
  ⟨hε₂, fun w hw => le_trans (hDec.2.1 w hw) hle,
    fun w hw => le_trans (hDec.2.2 w hw) hle⟩


/--
[decidesWithError_mono](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.TuringMachine.decidesWithError_mono := @_root_.decidesWithError_mono_path


/--
[error_reduction_lt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma error_reduction_lt_path
  {ε : ℚ}
-- given
  (hε_pos : 0 < ε)
  (hε_lt : ε < 1 / 2) :
-- imply
  ε ^ 2 * (3 - 2 * ε) < ε := by
-- proof
  have h1 : ε * (3 - 2 * ε) < 1 := by nlinarith
  nlinarith [sq_nonneg ε]


/--
[error_reduction_lt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.TuringMachine.error_reduction_lt := @_root_.error_reduction_lt_path


/--
[error_reduction_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma error_reduction_pos_path
  {ε : ℚ}
-- given
  (hε_pos : 0 < ε)
  (hε_lt : ε < 1 / 2) :
-- imply
  0 < ε ^ 2 * (3 - 2 * ε) := by
-- proof
  apply mul_pos (sq_pos_of_pos hε_pos)
  linarith


/--
[error_reduction_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.TuringMachine.error_reduction_pos := @_root_.error_reduction_pos_path


/--
[error_reduction_lt_half](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma error_reduction_lt_half_path
  {ε : ℚ}
-- given
  (hε_pos : 0 < ε)
  (hε_lt : ε < 1 / 2) :
-- imply
  ε ^ 2 * (3 - 2 * ε) < 1 / 2 :=
-- proof
  lt_trans (error_reduction_lt_path ε hε_pos hε_lt) hε_lt


/--
[error_reduction_lt_half](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.TuringMachine.error_reduction_lt_half := @_root_.error_reduction_lt_half_path


/--
[iterError_pos_and_lt_half](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma iterError_pos_and_lt_half_path
  {ε₁ : ℚ}
-- given
  (hε₁_pos : 0 < ε₁)
  (hε₁_lt : ε₁ < 1 / 2) :
-- imply
  ∀ n, 0 < iterError ε₁ n ∧ iterError ε₁ n < 1 / 2 := by
-- proof
  intro n; induction n with
  | zero => exact ⟨hε₁_pos, hε₁_lt⟩
  | succ n ih =>
    constructor
    · exact error_reduction_pos_path _ ih.1 ih.2
    · exact error_reduction_lt_half_path _ ih.1 ih.2


/--
[iterError_pos_and_lt_half](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.TuringMachine.iterError_pos_and_lt_half := @_root_.iterError_pos_and_lt_half_path


/--
[iterError_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma iterError_pos_path
  {ε₁ : ℚ}
  {n : ℕ}
-- given
  (hε₁_pos : 0 < ε₁)
  (hε₁_lt : ε₁ < 1 / 2) :
-- imply
  0 < iterError ε₁ n :=
-- proof
  (iterError_pos_and_lt_half_path ε₁ hε₁_pos hε₁_lt n).1


/--
[iterError_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.TuringMachine.iterError_pos := @_root_.iterError_pos_path


/--
[iterError_lt_half](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma iterError_lt_half_path
  {ε₁ : ℚ}
  {n : ℕ}
-- given
  (hε₁_pos : 0 < ε₁)
  (hε₁_lt : ε₁ < 1 / 2) :
-- imply
  iterError ε₁ n < 1 / 2 :=
-- proof
  (iterError_pos_and_lt_half_path ε₁ hε₁_pos hε₁_lt n).2


/--
[iterError_lt_half](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.TuringMachine.iterError_lt_half := @_root_.iterError_lt_half_path


/--
[iterError_eventually_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma iterError_eventually_le_path
  {ε₁ ε₂ : ℚ}
-- given
  (hε₁_pos : 0 < ε₁)
  (hε₁_lt : ε₁ < 1 / 2)
  (hε₂_pos : 0 < ε₂) :
-- imply
  ∃ n, iterError ε₁ n ≤ ε₂ := by
-- proof
  set r := ε₁ * (3 - 2 * ε₁) with hr_def
  have hr_pos : (0 : ℚ) < r := by rw [hr_def]; nlinarith
  have hr_lt : r < 1 := by rw [hr_def]; nlinarith
  have bound : ∀ n, iterError ε₁ n ≤ ε₁ * r ^ n := by
    intro n; induction n with
    | zero => simp [iterError]
    | succ n ih =>
      have hiter_pos := iterError_pos_path ε₁ hε₁_pos hε₁_lt n
      have hiter_lt := iterError_lt_half_path ε₁ hε₁_pos hε₁_lt n
      have hiter_le : iterError ε₁ n ≤ ε₁ := by
        clear ih; induction n with
        | zero => simp [iterError]
        | succ m ihm =>
          exact le_trans (le_of_lt (error_reduction_lt_path _
            (iterError_pos_path ε₁ hε₁_pos hε₁_lt m)
            (iterError_lt_half_path ε₁ hε₁_pos hε₁_lt m)))
            (ihm (iterError_pos_path ε₁ hε₁_pos hε₁_lt m)
              (iterError_lt_half_path ε₁ hε₁_pos hε₁_lt m))
      have ratio_bound : iterError ε₁ n * (3 - 2 * iterError ε₁ n) ≤ r := by
        rw [hr_def]; nlinarith
      show iterError ε₁ n ^ 2 * (3 - 2 * iterError ε₁ n) ≤ ε₁ * r ^ (n + 1)
      have h1 : iterError ε₁ n ^ 2 * (3 - 2 * iterError ε₁ n) =
        iterError ε₁ n * (iterError ε₁ n * (3 - 2 * iterError ε₁ n)) := by ring
      rw [h1, pow_succ]
      calc iterError ε₁ n * (iterError ε₁ n * (3 - 2 * iterError ε₁ n))
        ≤ iterError ε₁ n * r :=
          mul_le_mul_of_nonneg_left ratio_bound (le_of_lt hiter_pos)
        _ ≤ (ε₁ * r ^ n) * r :=
          mul_le_mul_of_nonneg_right ih (le_of_lt hr_pos)
        _ = ε₁ * (r ^ n * r) := by ring
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε₂_pos hε₁_pos) hr_lt
  refine ⟨n, le_trans (bound n) (le_of_lt ?_)⟩
  rwa [lt_div_iff₀ hε₁_pos, mul_comm] at hn
/-- **Amplification Lemma for BPP (Sipser, Lecture 23).** If `M₁` is a
polynomial-time PTM deciding `A` with error `ε₁ < 1/2`, then for any
`0 < ε₂ < 1/2` there is an equivalent polynomial-time PTM `M₂` deciding `A`
with error `ε₂`. The proof iterates `one_step_majority_vote` until the error
drops below `ε₂`. -/
open TuringMachine


/--
[iterError_eventually_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.TuringMachine.iterError_eventually_le := @_root_.iterError_eventually_le_path


/--
[eqROBP_numBits_poly](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma eqROBP_numBits_poly_path :
-- imply
  IsBigO eqROBP_numBits (fun n => n ^ 2) :=
-- proof
  ⟨2, 1, by norm_num, fun n hn => by simp [eqROBP_numBits]; nlinarith [Nat.one_le_iff_ne_zero.mpr (by omega : n ≠ 0)]⟩


/--
[eqROBP_numBits_poly](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.BranchingPrograms.eqROBP_numBits_poly := @_root_.eqROBP_numBits_poly_path


/--
[edgeFactor_true](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma edgeFactor_true_path
  [p₁(r) = p₂(r)]
  {m : ℕ}
  [CommRing R]
  {i : Fin m} :
-- imply
  edgeFactor R i true = MvPolynomial.X i := by
-- proof
  simp [edgeFactor]


/--
[edgeFactor_true](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.BranchingPrograms.edgeFactor_true := @_root_.edgeFactor_true_path


/--
[edgeFactor_false](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma edgeFactor_false_path
  [p₁(r) = p₂(r)]
  {m : ℕ}
  [CommRing R]
  {i : Fin m} :
-- imply
  edgeFactor R i false = 1 - MvPolynomial.X i := by
-- proof
  simp [edgeFactor]


/--
[edgeFactor_false](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.BranchingPrograms.edgeFactor_false := @_root_.edgeFactor_false_path


/--
[degreeOf_X_le_one'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma degreeOf_X_le_one'_path
  [p₁(r) = p₂(r)]
  {m : ℕ}
  [CommRing R]
  {i j : Fin m} :
-- imply
  degreeOf j (X i : MvPolynomial (Fin m) R) ≤ 1 := by
-- proof
  rw [degreeOf_le_iff]
  intro d hd
  have : d ∈ ({Finsupp.single i 1} : Finset (Fin m →₀ ℕ)) :=
    support_monomial_subset hd
  rw [Finset.mem_singleton] at this
  subst this
  simp only [Finsupp.single_apply]
  split_ifs <;> omega


/--
[degreeOf_X_le_one'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.BranchingPrograms.degreeOf_X_le_one' := @_root_.degreeOf_X_le_one'_path


/--
[degreeOf_edgeFactor_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma degreeOf_edgeFactor_le_path
  [p₁(r) = p₂(r)]
  {m : ℕ}
  [CommRing R]
  {i j : Fin m}
  {b : Bool} :
-- imply
  degreeOf j (edgeFactor R i b) ≤ 1 := by
-- proof
  cases b with
  | true =>
    simp only [edgeFactor_true_path]
    exact degreeOf_X_le_one'_path i j
  | false =>
    simp only [edgeFactor_false_path]
    calc degreeOf j (1 - X i : MvPolynomial (Fin m) R)
      ≤ max (degreeOf j (1 : MvPolynomial (Fin m) R))
        (degreeOf j (X i : MvPolynomial (Fin m) R)) :=
        degreeOf_sub_le j 1 (X i)
      _ ≤ max 0 1 := by
        apply max_le_max
        · exact le_of_eq (degreeOf_one j)
        · exact degreeOf_X_le_one'_path i j
      _ = 1 := by norm_num


/--
[degreeOf_edgeFactor_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.BranchingPrograms.degreeOf_edgeFactor_le := @_root_.degreeOf_edgeFactor_le_path


/--
[degreeOf_X_of_ne'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma degreeOf_X_of_ne'_path
  [p₁(r) = p₂(r)]
  {m : ℕ}
  [CommRing R]
  {i j : Fin m}
-- given
  (hij : j ≠ i) :
-- imply
  degreeOf j (X i : MvPolynomial (Fin m) R) = 0 := by
-- proof
  apply Nat.le_zero.mp
  rw [degreeOf_le_iff]
  intro d hd
  have : d ∈ ({Finsupp.single i 1} : Finset (Fin m →₀ ℕ)) :=
    support_monomial_subset hd
  rw [Finset.mem_singleton] at this
  subst this
  simp [hij]


/--
[degreeOf_X_of_ne'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.BranchingPrograms.degreeOf_X_of_ne' := @_root_.degreeOf_X_of_ne'_path


/--
[degreeOf_edgeFactor_of_ne](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma degreeOf_edgeFactor_of_ne_path
  [p₁(r) = p₂(r)]
  {m : ℕ}
  [CommRing R]
  {i j : Fin m}
  {b : Bool}
-- given
  (hij : j ≠ i) :
-- imply
  degreeOf j (edgeFactor R i b) = 0 := by
-- proof
  cases b with
  | true =>
    simp only [edgeFactor_true_path]
    exact degreeOf_X_of_ne'_path i j hij
  | false =>
    simp only [edgeFactor_false_path]
    apply Nat.le_zero.mp
    calc degreeOf j (1 - X i : MvPolynomial (Fin m) R)
      ≤ max (degreeOf j (1 : MvPolynomial (Fin m) R))
        (degreeOf j (X i : MvPolynomial (Fin m) R)) :=
        degreeOf_sub_le j 1 (X i)
      _ = max 0 0 := by
        rw [degreeOf_one, degreeOf_X_of_ne'_path i j hij]
      _ = 0 := by norm_num


/--
[degreeOf_edgeFactor_of_ne](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.BranchingPrograms.degreeOf_edgeFactor_of_ne := @_root_.degreeOf_edgeFactor_of_ne_path


/--
[degreeOf_pathMonomial_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma degreeOf_pathMonomial_le_path
  [p₁(r) = p₂(r)]
  {m : ℕ}
  [CommRing R]
  {a : Fin m → Bool}
  {j : Fin m} :
-- imply
  degreeOf j (pathMonomial R a) ≤ 1 := by
-- proof
  unfold pathMonomial
  calc degreeOf j (∏ i : Fin m, edgeFactor R i (a i))
    ≤ ∑ i : Fin m, degreeOf j (edgeFactor R i (a i)) :=
      degreeOf_prod_le j Finset.univ _
    _ ≤ ∑ i : Fin m, (if j = i then 1 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hij
      · subst hij
        exact degreeOf_edgeFactor_le_path j j (a j)
      · exact le_of_eq (degreeOf_edgeFactor_of_ne_path i j (a i) hij)
    _ = 1 := by simp


/--
[degreeOf_pathMonomial_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
public abbrev TuringMachine.BranchingPrograms.degreeOf_pathMonomial_le := @_root_.degreeOf_pathMonomial_le_path


/--
[arithmetize_degreeOf_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Probabilistic.lean)
-/
@[path]
private lemma arithmetize_degreeOf_le_path
  [p₁(r) = p₂(r)]
  {m : ℕ}
  [CommRing R]
  {bp : BranchingProgram m}
  {j : Fin m} :
-- imply
  degreeOf j (arithmetize R bp) ≤ 1 := by
-- proof
  unfold arithmetize arithmetizeFn
  calc degreeOf j (∑ a ∈ Finset.univ.filter (fun a => bp.eval a = true), pathMonomial R a)
    ≤ (Finset.univ.filter (fun a => bp.eval a = true)).sup
      (fun a => degreeOf j (pathMonomial R a)) :=
      degreeOf_sum_le j _ _
    _ ≤ 1 := by
      apply Finset.sup_le
      intro a _
      exact degreeOf_pathMonomial_le_path a j


-- created on 2026-10-23
-- updated on 2026-12-30