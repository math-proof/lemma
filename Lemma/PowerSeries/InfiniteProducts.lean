module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.RingTheory.PowerSeries.InfiniteProducts
public import Theorem.PowerSeries.Limits
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open PowerSeries
open scoped BigOperators


/-- For a multipliable family, the `x^n`-coefficient of the infinite product
is well-defined: it equals the `x^n`-coefficient of any finite partial product
that determines it.
(Label: prop.fps.multipliable.prod-wd) -/
@[path]
private lemma main {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {M₁ M₂ : Finset I} {n : ℕ}
    (h₁ : DeterminesCoeffInProd a M₁ n) (h₂ : DeterminesCoeffInProd a M₂ n) :
    (∏ i ∈ M₁, a i).coeff n = (∏ i ∈ M₂, a i).coeff n := by
  classical
  -- Use M₁ ∪ M₂ as a common superset
  have hM₁_sub : M₁ ⊆ M₁ ∪ M₂ := Finset.subset_union_left
  have hM₂_sub : M₂ ⊆ M₁ ∪ M₂ := Finset.subset_union_right
  -- Apply h₁ and h₂ to the union
  have eq₁ := h₁ (M₁ ∪ M₂) hM₁_sub
  have eq₂ := h₂ (M₁ ∪ M₂) hM₂_sub
  -- eq₁ : (∏ i ∈ M₁ ∪ M₂, a i).coeff n = (∏ i ∈ M₁, a i).coeff n
  -- eq₂ : (∏ i ∈ M₁ ∪ M₂, a i).coeff n = (∏ i ∈ M₂, a i).coeff n
  rw [← eq₁, eq₂]

/-- The `n`-th coefficient of the infinite product equals the `n`-th coefficient of
any finite partial product that determines it.
(Label: def.fps.multipliable part (b)) -/
@[path]
private lemma tprod_coeff_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} (ha : PowerSeries.Multipliable a) {M : Finset I} {n : ℕ}
    (hM : DeterminesCoeffInProd a M n) :
    (PowerSeries.tprod a ha).coeff n = (∏ i ∈ M, a i).coeff n := by
  unfold PowerSeries.tprod
  simp only [coeff_mk]
  unfold tprodCoeff
  exact main (ha n).choose_spec hM
/-- Helper: (1-a)(1+a) = 1 - a^2 for power series. -/
@[path]
private lemma one_sub_mul_one_add_path {R : Type*} [CommRing R] (a : PowerSeries R) : (1 - a) * (1 + a) = 1 - a^2 := by ring

/-- Key induction: (1 - X) * ∏_{i=0}^m (1 + X^{2^i}) = 1 - X^{2^{m+1}}. -/
@[path]
private lemma one_sub_X_mul_prod_eq_path {R : Type*} [CommRing R] (m : ℕ) :
    (1 - X) * ∏ i ∈ Finset.range (m + 1), (1 + (X : PowerSeries R) ^ 2 ^ i) =
    1 - X ^ 2 ^ (m + 1) := by
  induction m with
  | zero =>
    have : ∏ i ∈ Finset.range 1, (1 + (X : PowerSeries R) ^ 2 ^ i) = 1 + X := by
      simp [Finset.range_one, pow_zero, pow_one]
    rw [this]
    ring
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have h : (1 - (X : PowerSeries R) ^ 2 ^ (n + 1)) * (1 + X ^ 2 ^ (n + 1)) =
             1 - X ^ 2 ^ (n + 2) := by
      rw [one_sub_mul_one_add_path]
      congr 1
      rw [← pow_mul, ← pow_succ]
    exact h

/-- The product of `(1 + x^{2^i})` for `i` from `0` to `m` equals `(1 - x^{2^{m+1}}) / (1 - x)`.
This is the finite version of the binary product identity.
(Label: eq.fps.prod.binary.1) -/
@[path]
private lemma prod_one_add_pow_two_eq_path {R : Type*} [CommRing R] (m : ℕ) :
    ∏ i ∈ Finset.range (m + 1), (1 + (X : PowerSeries R) ^ 2 ^ i) =
    (1 - X ^ 2 ^ (m + 1)) * invOfUnit (1 - X) 1 := by
  have h := one_sub_X_mul_prod_eq_path (R := R) m
  have hconst : constantCoeff (1 - (X : PowerSeries R)) = 1 := by simp
  calc ∏ i ∈ Finset.range (m + 1), (1 + (X : PowerSeries R) ^ 2 ^ i)
      = 1 * ∏ i ∈ Finset.range (m + 1), (1 + X ^ 2 ^ i) := by ring
    _ = invOfUnit (1 - X) 1 * (1 - X) * ∏ i ∈ Finset.range (m + 1), (1 + X ^ 2 ^ i) := by
        rw [invOfUnit_mul (1 - X) 1 hconst]
    _ = invOfUnit (1 - X) 1 * ((1 - X) * ∏ i ∈ Finset.range (m + 1), (1 + X ^ 2 ^ i)) := by ring
    _ = invOfUnit (1 - X) 1 * (1 - X ^ 2 ^ (m + 1)) := by rw [h]
    _ = (1 - X ^ 2 ^ (m + 1)) * invOfUnit (1 - X) 1 := by ring

/-- If `M₁` determines the `x^n` coefficient and `M₁ ⊆ M₂`, then `M₂` also determines it. -/
@[path]
private lemma determinesCoeffInProd_mono_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {M₁ M₂ : Finset I} {n : ℕ}
    (h : DeterminesCoeffInProd a M₁ n) (hsub : M₁ ⊆ M₂) : DeterminesCoeffInProd a M₂ n := by
  intro J hJ
  have hM₁J : M₁ ⊆ J := hsub.trans hJ
  rw [h J hM₁J, h M₂ hsub]


/-- If `M₁` determines the `x^n` coefficient in a sum and `M₁ ⊆ M₂`, then `M₂` also determines it. -/
@[path]
private lemma determinesCoeffInSum_mono_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {M₁ M₂ : Finset I} {n : ℕ}
    (h : DeterminesCoeffInSum a M₁ n) (hsub : M₁ ⊆ M₂) : DeterminesCoeffInSum a M₂ n := by
  intro J hJ
  have hM₁J : M₁ ⊆ J := hsub.trans hJ
  rw [h J hM₁J, h M₂ hsub]

/-- For a finite index set, every coefficient in a product is finitely determined.
(Label: def.fps.xn-coeff-fin-determined) -/
@[path]
private lemma coeffFinitelyDeterminedInProd_of_finite_path {R : Type*} [CommRing R] [Fintype I] (a : I → PowerSeries R) (n : ℕ) :
    CoeffFinitelyDeterminedInProd a n := by
  use Finset.univ
  intro J hJ
  have hJeq : J = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    exact hJ (Finset.mem_univ x)
  simp [hJeq]

/-- For a finite index set, every coefficient in a sum is finitely determined.
(Label: def.fps.xn-coeff-fin-determined) -/
@[path]
private lemma coeffFinitelyDeterminedInSum_of_finite_path {R : Type*} [CommRing R] [Fintype I] (a : I → PowerSeries R) (n : ℕ) :
    CoeffFinitelyDeterminedInSum a n := by
  use Finset.univ
  intro J hJ
  have hJeq : J = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    exact hJ (Finset.mem_univ x)
  simp [hJeq]

/-- The empty set determines the `x^n`-coefficient in a sum if and only if
all terms have zero `x^n`-coefficient.
(Label: def.fps.xn-coeff-fin-determined) -/
@[path]
private lemma determinesCoeffInSum_empty_iff_path {R : Type*} [CommRing R] {I : Type*} (a : I → PowerSeries R) (n : ℕ) :
    DeterminesCoeffInSum a ∅ n ↔ ∀ i : I, (a i).coeff n = 0 := by
  constructor
  · intro h i
    have hJ : (∅ : Finset I) ⊆ {i} := Finset.empty_subset _
    have heq := h {i} hJ
    simp only [Finset.sum_singleton, Finset.sum_empty, map_zero] at heq
    exact heq
  · intro hall J _
    simp only [Finset.sum_empty, map_zero]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    exact hall i

/-- The empty set determines the `x^n`-coefficient in a product if and only if
the product of any finite subset has the same `x^n`-coefficient as 1.
(Label: def.fps.xn-coeff-fin-determined) -/
@[path]
private lemma determinesCoeffInProd_empty_iff_path {R : Type*} [CommRing R] {I : Type*} (a : I → PowerSeries R) (n : ℕ) :
    DeterminesCoeffInProd a ∅ n ↔ ∀ J : Finset I, (∏ i ∈ J, a i).coeff n = (1 : PowerSeries R).coeff n := by
  constructor
  · intro h J
    have hJ : (∅ : Finset I) ⊆ J := Finset.empty_subset _
    have heq := h J hJ
    simp only [Finset.prod_empty] at heq
    exact heq
  · intro hall J _
    simp only [Finset.prod_empty]
    exact hall J

/-- The value of the finitely determined coefficient in a sum is unique:
for any two determining sets, the coefficient values agree.
(Label: def.fps.xn-coeff-fin-determined) -/
@[path]
private lemma coeffFinitelyDeterminedInSum_value_unique_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {n : ℕ}
    {M₁ M₂ : Finset I}
    (hM₁ : DeterminesCoeffInSum a M₁ n) (hM₂ : DeterminesCoeffInSum a M₂ n) :
    (∑ i ∈ M₁, a i).coeff n = (∑ i ∈ M₂, a i).coeff n := by
  classical
  have hM₁_sub : M₁ ⊆ M₁ ∪ M₂ := Finset.subset_union_left
  have hM₂_sub : M₂ ⊆ M₁ ∪ M₂ := Finset.subset_union_right
  rw [← hM₁ (M₁ ∪ M₂) hM₁_sub, hM₂ (M₁ ∪ M₂) hM₂_sub]

/-- The value of the finitely determined coefficient in a product is unique:
for any two determining sets, the coefficient values agree.
(Label: def.fps.xn-coeff-fin-determined) -/
@[path]
private lemma coeffFinitelyDeterminedInProd_value_unique_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {n : ℕ}
    {M₁ M₂ : Finset I}
    (hM₁ : DeterminesCoeffInProd a M₁ n) (hM₂ : DeterminesCoeffInProd a M₂ n) :
    (∏ i ∈ M₁, a i).coeff n = (∏ i ∈ M₂, a i).coeff n := by
  classical
  have hM₁_sub : M₁ ⊆ M₁ ∪ M₂ := Finset.subset_union_left
  have hM₂_sub : M₂ ⊆ M₁ ∪ M₂ := Finset.subset_union_right
  rw [← hM₁ (M₁ ∪ M₂) hM₁_sub, hM₂ (M₁ ∪ M₂) hM₂_sub]

/-- If all but finitely many terms have zero `x^n`-coefficient, then the
`x^n`-coefficient in the sum is finitely determined.
(Label: def.fps.xn-coeff-fin-determined) -/
@[path]
private lemma coeffFinitelyDeterminedInSum_of_finite_support_path {R : Type*} [CommRing R] {I : Type*} (a : I → PowerSeries R) (n : ℕ)
    (h : {i : I | (a i).coeff n ≠ 0}.Finite) : CoeffFinitelyDeterminedInSum a n := by
  classical
  use h.toFinset
  intro J hJ
  rw [← Finset.sum_sdiff hJ, map_add]
  suffices hsuff : (∑ x ∈ J \ h.toFinset, a x).coeff n = 0 by simp [hsuff]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq, not_not] at hi
  exact hi.2


/-- A family of FPS is summable if and only if each coefficient in its sum is finitely determined.
(Label: prop.fps.summable=fin-det part (a)) -/
@[path]
private lemma summable_iff_coeff_finitely_determined_path {R : Type*} [CommRing R] {I : Type*} (a : I → PowerSeries R) :
    (∀ n : ℕ, {i : I | (a i).coeff n ≠ 0}.Finite) ↔
    (∀ n : ℕ, CoeffFinitelyDeterminedInSum a n) := by
  classical
  constructor
  · -- Forward direction: if only finitely many have non-zero n-th coeff, then finitely determined
    intro hfin n
    -- Take M to be the finite set of indices with non-zero n-th coefficient
    let M := (hfin n).toFinset
    use M
    intro J hMJ
    -- The sum over J equals sum over M plus sum over J \ M
    rw [← Finset.sum_sdiff hMJ]
    simp only [map_add]
    -- The sum over J \ M has zero n-th coefficient
    suffices h : (∑ x ∈ J \ M, a x).coeff n = 0 by simp [h]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_sdiff] at hi
    have hnotM := hi.2
    have : i ∉ (hfin n).toFinset := hnotM
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq, not_not] at this
    exact this
  · -- Backward direction: if finitely determined, then only finitely many non-zero
    intro hdet n
    obtain ⟨M, hM⟩ := hdet n
    -- Show that any i ∉ M has (a i).coeff n = 0
    apply Set.Finite.subset M.finite_toSet
    intro i hi
    simp only [Finset.mem_coe]
    by_contra h
    -- Consider J = M ∪ {i}
    have hJ : M ⊆ insert i M := Finset.subset_insert i M
    have heq := hM (insert i M) hJ
    rw [Finset.sum_insert h, map_add] at heq
    simp only [Set.mem_ofPred_eq, ne_eq] at hi
    -- heq says (a i).coeff n + (∑ M) = (∑ M), so (a i).coeff n = 0
    have hzero : (a i).coeff n = 0 := by
      have h1 : (a i).coeff n + (∑ x ∈ M, a x).coeff n = (∑ x ∈ M, a x).coeff n := heq
      calc (a i).coeff n = (a i).coeff n + (∑ x ∈ M, a x).coeff n - (∑ x ∈ M, a x).coeff n := by ring
        _ = (∑ x ∈ M, a x).coeff n - (∑ x ∈ M, a x).coeff n := by rw [h1]
        _ = 0 := by ring
    exact hi hzero

/-- For a finite family, the infinite product definition agrees with the finite product.
(Label: prop.fps.multipliable.prod-wd2) -/
@[path]
private lemma tprod_eq_finprod_path {R : Type*} [CommRing R] [Fintype I] (a : I → PowerSeries R) (ha : PowerSeries.Multipliable a) :
    PowerSeries.tprod a ha = ∏ i : I, a i := by
  ext n
  have huniv : DeterminesCoeffInProd a Finset.univ n := by
    intro J hJ
    have hJeq : J = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      exact hJ (Finset.mem_univ x)
    simp [hJeq]
  rw [tprod_coeff_path ha huniv]

/-- An `x^n`-approximator is also an `x^m`-approximator for any `m ≤ n`.
(Label: def.fps.infprod-approx) -/
@[path]
private lemma isXnApproximator_mono_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {M : Finset I} {n m : ℕ}
    (hM : IsXnApproximator a M n) (hmn : m ≤ n) : IsXnApproximator a M m := by
  intro k hk
  exact hM k (le_trans hk hmn)

/-- If `M` is an `x^n`-approximator and `M ⊆ N`, then `N` is also an `x^n`-approximator.
(Label: def.fps.infprod-approx) -/
@[path]
private lemma isXnApproximator_superset_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {M N : Finset I} {n : ℕ}
    (hM : IsXnApproximator a M n) (hMN : M ⊆ N) : IsXnApproximator a N n := by
  intro m hm
  exact determinesCoeffInProd_mono_path (hM m hm) hMN

/-- The empty set is an `x^n`-approximator if and only if all `a_i = 1`.
More precisely, if the family has all entries equal to 1, then ∅ is an approximator.
(Label: def.fps.infprod-approx) -/
@[path]
private lemma isXnApproximator_empty_of_forall_eq_one_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R}
    (ha : ∀ i, a i = 1) (n : ℕ) : IsXnApproximator a ∅ n := by
  intro m _ J _
  simp only [Finset.prod_empty]
  have h : ∏ i ∈ J, a i = 1 := by
    apply Finset.prod_eq_one
    intro i _
    exact ha i
  rw [h]

/-- An `x^n`-approximator always determines the `x^n`-coefficient.
(Label: def.fps.infprod-approx) -/
@[path]
private lemma isXnApproximator_determines_coeff_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {M : Finset I} {n : ℕ}
    (hM : IsXnApproximator a M n) : DeterminesCoeffInProd a M n :=
  hM n (le_refl n)

/-- For a multipliable family, there exists an `x^n`-approximator for each `n`.
(Label: lem.fps.mulable.approx) -/
@[path]
private lemma exists_xn_approximator_path {R : Type*} [CommRing R] [DecidableEq I] (a : I → PowerSeries R) (ha : PowerSeries.Multipliable a) (n : ℕ) :
    ∃ M : Finset I, IsXnApproximator a M n := by
  -- For each m ≤ n, get a finite set that determines the x^m coefficient
  have hM : ∀ m ≤ n, ∃ M : Finset I, DeterminesCoeffInProd a M m := fun m _ => ha m
  -- Use classical choice to get the sets
  choose f hf using hM
  -- Take the union of all these sets
  let M := Finset.biUnion (Finset.range (n + 1)) (fun m => if h : m ≤ n then f m h else ∅)
  use M
  intro m hm
  -- Show M determines the x^m coefficient
  apply determinesCoeffInProd_mono_path (hf m hm)
  -- Show f m hm ⊆ M
  intro i hi
  simp only [M, Finset.mem_biUnion]
  refine ⟨m, ?_, ?_⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  · simp [hm, hi]


/-- If `f` has zero coefficients for `x^0, ..., x^n`, then multiplying by `(1 + f)`
doesn't change the first `n+1` coefficients.
(Label: lem.fps.prod.irlv.1) -/
@[path]
private lemma coeff_mul_one_add_eq_of_coeff_zero_path {R : Type*} [CommRing R] {a f : PowerSeries R} {n : ℕ}
    (hf : ∀ m ≤ n, f.coeff m = 0) (m : ℕ) (hm : m ≤ n) :
    (a * (1 + f)).coeff m = a.coeff m := by
  -- Expand: a * (1 + f) = a + a * f
  rw [mul_add, mul_one]
  -- So (a * (1 + f)).coeff m = a.coeff m + (a * f).coeff m
  rw [(coeff m).map_add]
  -- It suffices to show (a * f).coeff m = 0
  suffices (a * f).coeff m = 0 by rw [this, add_zero]
  -- Use the convolution formula for multiplication
  rw [coeff_mul]
  -- Each term in the sum is 0 because f.coeff j = 0 for j ≤ m ≤ n
  apply Finset.sum_eq_zero
  intro ⟨i, j⟩ hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  -- Since i + j = m and m ≤ n, we have j ≤ m ≤ n
  have hj : j ≤ n := by omega
  rw [hf j hj, mul_zero]

/-- Extension of the irrelevant factor lemma to finite products.
(Label: lem.fps.prod.irlv.fin) -/
@[path]
private lemma coeff_mul_prod_one_add_eq_path {R : Type*} [CommRing R] {I : Type*} {a : PowerSeries R} {J : Finset I} {f : I → PowerSeries R}
    {n : ℕ} (hf : ∀ i ∈ J, ∀ m ≤ n, (f i).coeff m = 0) (m : ℕ) (hm : m ≤ n) :
    (a * ∏ i ∈ J, (1 + f i)).coeff m = a.coeff m := by
  classical
  -- Induction on J, generalizing a
  induction J using Finset.induction_on generalizing a with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.prod_insert hj]
    -- The goal is (a * ((1 + f j) * ∏ i ∈ J, (1 + f i))).coeff m = a.coeff m
    -- Rewrite using associativity
    rw [← mul_assoc]
    -- Now the goal is ((a * (1 + f j)) * ∏ i ∈ J, (1 + f i)).coeff m = a.coeff m
    have hfj : ∀ k ≤ n, (f j).coeff k = 0 := fun k hk => hf j (Finset.mem_insert_self j J) k hk
    -- Apply the induction hypothesis to (a * (1 + f j))
    have hf' : ∀ i ∈ J, ∀ k ≤ n, (f i).coeff k = 0 :=
      fun i hi k hk => hf i (Finset.mem_insert_of_mem hi) k hk
    rw [ih hf']
    -- Now apply the single-factor lemma
    exact coeff_mul_one_add_eq_of_coeff_zero_path hfj m hm


/-- If `(f_i)_{i ∈ I}` is a summable family of FPS, then `(1 + f_i)_{i ∈ I}` is multipliable.
This is the main criterion for multipliability.
(Label: thm.fps.1+f-mulable) -/
@[path]
private lemma multipliable_one_add_of_summable_path {R : Type*} [CommRing R] {I : Type*} {f : I → PowerSeries R}
    (hf : ∀ n : ℕ, {i : I | (f i).coeff n ≠ 0}.Finite) :
    PowerSeries.Multipliable (fun i => 1 + f i) := by
  classical
  intro n
  -- For each m ≤ n, get the finite set of indices with nonzero m-th coefficient
  let M_m : (m : ℕ) → (hm : m ≤ n) → Finset I := fun m _ => (hf m).toFinset
  -- Take the union of all these sets
  let M : Finset I := Finset.biUnion (Finset.range (n + 1)) fun m =>
    if h : m ≤ n then M_m m h else ∅
  use M
  intro J hMJ
  -- For i ∉ M, we have (f i).coeff m = 0 for all m ≤ n
  have h_zero : ∀ i ∈ J \ M, ∀ m ≤ n, (f i).coeff m = 0 := by
    intro i hi m hm
    simp only [Finset.mem_sdiff] at hi
    obtain ⟨_, hi_not_M⟩ := hi
    -- If (f i).coeff m ≠ 0, then i ∈ M_m m hm ⊆ M
    by_contra h_ne
    apply hi_not_M
    simp only [M, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨m, Nat.lt_succ_of_le hm, ?_⟩
    simp only [hm, dite_true, M_m]
    rw [Set.Finite.mem_toFinset]
    exact h_ne
  -- Split J = M ∪ (J \ M)
  have hJ_split : J = M ∪ (J \ M) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hx
      by_cases hxM : x ∈ M
      · left; exact hxM
      · right; exact ⟨hx, hxM⟩
    · intro hx
      cases hx with
      | inl h => exact hMJ h
      | inr h => exact h.1
  have h_disj : Disjoint M (J \ M) := Finset.disjoint_sdiff
  -- Rewrite both products
  conv_lhs => rw [hJ_split, Finset.prod_union h_disj]
  -- The product over M is common to both sides
  -- The product over J \ M doesn't change coefficients up to n
  suffices h : ∀ m ≤ n, ((∏ i ∈ M, (1 + f i)) * ∏ i ∈ J \ M, (1 + f i)).coeff m =
      (∏ i ∈ M, (1 + f i)).coeff m by
    exact h n (le_refl n)
  intro m hm
  -- Apply the lemma: multiplying by ∏_{i ∈ J \ M} (1 + f_i) doesn't change first n+1 coeffs
  -- because for i ∈ J \ M, (f i).coeff k = 0 for all k ≤ n
  exact coeff_mul_prod_one_add_eq_path h_zero m hm


/-- If all but finitely many entries of a family equal `1`, the family is multipliable.
(Label: prop.fps.1-mulable) -/
@[path]
private lemma multipliable_of_finite_ne_one_path {R : Type*} [CommRing R] {I : Type*} (a : I → PowerSeries R)
    (h : {i : I | a i ≠ 1}.Finite) : PowerSeries.Multipliable a := by
  classical
  intro n
  use h.toFinset
  intro J hMJ
  -- Split J into M ∪ (J \ M) where elements in J \ M have a i = 1
  rw [show J = h.toFinset ∪ (J \ h.toFinset) by simp [Finset.union_sdiff_of_subset hMJ]]
  rw [Finset.prod_union (Finset.disjoint_sdiff)]
  -- For elements in J \ M, we have a i = 1 since they're not in {i | a i ≠ 1}
  have h_ones : ∏ i ∈ (J \ h.toFinset), a i = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have : i ∉ h.toFinset := Finset.mem_sdiff.mp hi |>.2
    rw [Set.Finite.mem_toFinset] at this
    simp only [Set.mem_ofPred_eq, not_not] at this
    exact this
  rw [h_ones, mul_one]

/-- The constant 1 family is always multipliable.
The empty set determines all coefficients since `∏_{i ∈ ∅} 1 = 1`.
(Label: def.fps.multipliable) -/
@[path]
private lemma multipliable_const_one_path {R : Type*} [CommRing R] {I : Type*} : PowerSeries.Multipliable (fun _ : I => (1 : PowerSeries R)) := by
  intro n
  use ∅
  intro J _
  simp only [Finset.prod_const_one]

/-- The product of all 1s is 1.
(Label: def.fps.multipliable) -/
@[path]
private lemma tprod_const_one_path {R : Type*} [CommRing R] {I : Type*} (h : PowerSeries.Multipliable (fun _ : I => (1 : PowerSeries R)) := multipliable_const_one_path) :
    PowerSeries.tprod (fun _ : I => (1 : PowerSeries R)) h = 1 := by
  ext n
  have hdet : DeterminesCoeffInProd (fun _ : I => (1 : PowerSeries R)) ∅ n := by
    intro J _
    simp only [Finset.prod_const_one]
  rw [tprod_coeff_path h hdet]
  simp only [Finset.prod_empty]

/-- For the empty index type, any family is trivially multipliable.
The empty set determines all coefficients since the product is 1.
(Label: def.fps.multipliable) -/
@[path]
private lemma multipliable_empty_path {R : Type*} [CommRing R] (a : Empty → PowerSeries R) : PowerSeries.Multipliable a := by
  intro n
  use ∅
  intro J _
  congr 1
  apply Finset.prod_eq_one
  intro x _
  exact x.elim

/-- For the empty index type, the infinite product is 1.
(Label: def.fps.multipliable) -/
@[path]
private lemma tprod_empty_path {R : Type*} [CommRing R] (a : Empty → PowerSeries R)
    (h : PowerSeries.Multipliable a := multipliable_empty_path a) :
    PowerSeries.tprod a h = 1 := by
  ext n
  have hdet : DeterminesCoeffInProd a ∅ n := by
    intro J _
    congr 1
    apply Finset.prod_eq_one
    intro x _
    exact x.elim
  rw [tprod_coeff_path h hdet]
  simp only [Finset.prod_empty]

/-- For a singleton index type, any family is multipliable.
(Label: def.fps.multipliable) -/
@[path]
private lemma multipliable_singleton_path {R : Type*} [CommRing R] [Unique I] (a : I → PowerSeries R) : PowerSeries.Multipliable a := by
  intro n
  use {default}
  intro J hJ
  have hJ_eq : J = {default} := by
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro _; exact Unique.eq_default x
    · intro h; subst h; exact hJ (Finset.mem_singleton_self default)
  simp [hJ_eq]

/-- For a singleton index type, the infinite product equals the single element.
(Label: def.fps.multipliable) -/
@[path]
private lemma tprod_singleton_path {R : Type*} [CommRing R] [Unique I] (a : I → PowerSeries R)
    (h : PowerSeries.Multipliable a := multipliable_singleton_path a) :
    PowerSeries.tprod a h = a default := by
  ext n
  have hdet : DeterminesCoeffInProd a {default} n := by
    intro J hJ
    have hJ_eq : J = {default} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro _; exact Unique.eq_default x
      · intro h'; subst h'; exact hJ (Finset.mem_singleton_self default)
    simp [hJ_eq]
  rw [tprod_coeff_path h hdet]
  simp only [Finset.prod_singleton]

/-- If a family contains `0` as an entry, it is multipliable (and the product is `0`).
(Label: rmk.fps.0-mulable) -/
@[path]
private lemma multipliable_of_zero_mem_path {R : Type*} [CommRing R] {I : Type*} (a : I → PowerSeries R) {j : I} (hj : a j = 0) :
    PowerSeries.Multipliable a := by
  intro n
  use {j}
  intro J hJ
  have h1 : ∏ i ∈ J, a i = 0 := by
    apply Finset.prod_eq_zero (hJ (Finset.mem_singleton_self j))
    exact hj
  have h2 : ∏ i ∈ {j}, a i = 0 := by
    simp [hj]
  simp [h1, h2]


/-- The family `(1 + x^{2^i})_{i ∈ ℕ}` is multipliable. -/
@[path]
private lemma multipliable_one_add_pow_two_path {R : Type*} [CommRing R] :
    PowerSeries.Multipliable (fun i : ℕ => (1 : PowerSeries R) + X ^ 2 ^ i) := by
  apply multipliable_one_add_of_summable_path
  intro n
  -- Need to show {i : ℕ | (X ^ 2 ^ i).coeff n ≠ 0}.Finite
  -- (X ^ 2^i).coeff n ≠ 0 iff n = 2^i
  -- For a given n, there is at most one i such that 2^i = n
  have h : {i : ℕ | (X ^ 2 ^ i : PowerSeries R).coeff n ≠ 0} ⊆ {i : ℕ | 2 ^ i = n} := by
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi ⊢
    simp only [coeff_X_pow] at hi
    split_ifs at hi with heq
    · exact heq.symm
    · exact (hi rfl).elim
  apply Set.Finite.subset _ h
  -- Now show {i : ℕ | 2 ^ i = n} is finite
  -- Since 2^i is injective, at most one i satisfies 2^i = n
  have inj : Function.Injective (fun i : ℕ => 2 ^ i) :=
    Nat.pow_right_injective (by omega : 2 > 1)
  -- The set is a subsingleton
  have hs : Set.Subsingleton {i : ℕ | 2 ^ i = n} := by
    intro x hx y hy
    simp only [Set.mem_ofPred_eq] at hx hy
    exact inj (hx.trans hy.symm)
  exact hs.finite

/-- Helper lemma: multiplying by (1 + X^k) doesn't change coefficients < k. -/
@[path]
private lemma coeff_mul_one_add_X_pow'_path {R : Type*} [CommRing R] [Nontrivial R] {f : R⟦X⟧} {k n : ℕ} (hk : n < k) :
    (f * (1 + X ^ k)).coeff n = f.coeff n := by
  simp only [mul_add, mul_one, map_add]
  have h : (f * X ^ k).coeff n = 0 := by
    rw [coeff_mul_of_lt_order]
    rw [order_X_pow]
    exact_mod_cast hk
  rw [h, add_zero]

/-- Helper lemma: Finset.range (n + 1) determines the n-th coefficient for the binary product family. -/
@[path]
private lemma range_determines_coeff_one_add_pow_two'_path {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    DeterminesCoeffInProd (fun i : ℕ => (1 : R⟦X⟧) + X ^ 2 ^ i)
      (Finset.range (n + 1)) n := by
  intro J hJ
  have hJeq : J = Finset.range (n + 1) ∪ (J \ Finset.range (n + 1)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hx
      by_cases hxn : x < n + 1
      · left; exact Finset.mem_range.mpr hxn
      · right; exact ⟨hx, fun h => hxn (Finset.mem_range.mp h)⟩
    · intro hx
      cases hx with
      | inl h => exact hJ (Finset.mem_range.mpr (Finset.mem_range.mp h))
      | inr h => exact h.1
  conv_lhs => rw [hJeq]
  rw [Finset.prod_union (Finset.disjoint_sdiff)]
  have hprod : ∀ S : Finset ℕ, (∀ i ∈ S, n + 1 ≤ i) →
      ((∏ i ∈ Finset.range (n + 1), ((1 : R⟦X⟧) + X ^ 2 ^ i)) *
       (∏ i ∈ S, ((1 : R⟦X⟧) + X ^ 2 ^ i))).coeff n =
      (∏ i ∈ Finset.range (n + 1), ((1 : R⟦X⟧) + X ^ 2 ^ i)).coeff n := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, mul_one]
    | @insert a s hnotin ih =>
      intro hS
      rw [Finset.prod_insert hnotin]
      conv_lhs =>
        rw [mul_comm ((1 : R⟦X⟧) + X ^ 2 ^ a) (∏ x ∈ s, _)]
        rw [← mul_assoc]
      have hk : n + 1 ≤ a := hS a (Finset.mem_insert_self a s)
      have h2k : n < 2 ^ a := by
        calc n < n + 1 := Nat.lt_succ_self n
          _ ≤ a := hk
          _ < 2 ^ a := Nat.lt_pow_self (by norm_num : 1 < 2)
      rw [coeff_mul_one_add_X_pow'_path h2k]
      apply ih
      intro i hi
      exact hS i (Finset.mem_insert_of_mem hi)
  apply hprod
  intro i hi
  simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi
  exact hi.2

/-- Helper lemma: (1 - X^k) * f has the same n-th coefficient as f when k > n. -/
@[path]
private lemma coeff_one_sub_X_pow_mul'_path {R : Type*} [CommRing R] [Nontrivial R] {f : R⟦X⟧} {k n : ℕ} (hk : n < k) :
    ((1 - X ^ k) * f).coeff n = f.coeff n := by
  simp only [sub_mul, one_mul, map_sub]
  have h : (X ^ k * f).coeff n = 0 := by
    rw [mul_comm]
    rw [coeff_mul_of_lt_order]
    rw [order_X_pow]
    exact_mod_cast hk
  rw [h, sub_zero]

/-- The infinite product `∏_{i ∈ ℕ} (1 + x^{2^i})` equals `1/(1-x)`.
This relates to the unique binary representation of natural numbers:
each natural number can be written uniquely as a sum of distinct powers of 2.
(Label: eq.fps.prod.binary.2) -/
@[path]
private lemma tprod_one_add_pow_two_eq_path {R : Type*} [CommRing R] :
    PowerSeries.tprod (fun i : ℕ => (1 : PowerSeries R) + X ^ 2 ^ i) multipliable_one_add_pow_two_path =
    invOfUnit (1 - X) 1 := by
  -- Handle the subsingleton case first
  cases subsingleton_or_nontrivial R with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    ext n
    -- Use tprod_coeff_path with M = Finset.range (n + 1)
    have hdet : DeterminesCoeffInProd (fun i : ℕ => (1 : R⟦X⟧) + X ^ 2 ^ i)
        (Finset.range (n + 1)) n := range_determines_coeff_one_add_pow_two'_path n
    rw [tprod_coeff_path multipliable_one_add_pow_two_path hdet]
    -- Now we need to show that the finite product has the same coefficient as invOfUnit (1 - X) 1
    rw [prod_one_add_pow_two_eq_path n]
    -- The finite product equals (1 - X^{2^{n+1}}) * invOfUnit (1 - X) 1
    -- Since 2^{n+1} > n, the coefficient n of this equals the coefficient n of invOfUnit (1 - X) 1
    have h2n : n < 2 ^ (n + 1) := by
      have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_pow_self (by norm_num : 1 < 2)
      omega
    exact coeff_one_sub_X_pow_mul'_path h2n


/-- If the subfamilies over `J` and `I \ J` are multipliable, then the entire family
is multipliable.
(Label: prop.fps.union-mulable part (a)) -/
@[path]
private lemma multipliable_of_union_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {J : Set I}
    (hJ : PowerSeries.Multipliable (fun i : J => a i))
    (hIJ : PowerSeries.Multipliable (fun i : ↑(Set.univ \ J) => a i)) :
    PowerSeries.Multipliable a := by
  classical
  intro n
  -- Get x^n-approximators for each subfamily
  obtain ⟨MJ, hMJ⟩ := exists_xn_approximator_path (fun i : J => a i) hJ n
  obtain ⟨MIJ, hMIJ⟩ := exists_xn_approximator_path (fun i : ↑(Set.univ \ J) => a i) hIJ n
  -- Map them to Finset I
  let MJ' : Finset I := MJ.map (Function.Embedding.subtype (· ∈ J))
  let MIJ' : Finset I := MIJ.map (Function.Embedding.subtype (· ∈ (Set.univ \ J)))
  -- The union should determine the coefficient
  use MJ' ∪ MIJ'
  intro K hK
  -- Split K into parts in J and not in J
  let KJ := K.filter (· ∈ J)
  let KIJ := K.filter (· ∉ J)
  -- Key: MJ' ⊆ KJ and MIJ' ⊆ KIJ
  have hMJ'_sub_KJ : MJ' ⊆ KJ := by
    intro x hx
    simp only [KJ, Finset.mem_filter]
    constructor
    · exact hK (Finset.mem_union_left _ hx)
    · simp only [MJ', Finset.mem_map, Function.Embedding.coe_subtype] at hx
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
      exact hy
  have hMIJ'_sub_KIJ : MIJ' ⊆ KIJ := by
    intro x hx
    simp only [KIJ, Finset.mem_filter]
    constructor
    · exact hK (Finset.mem_union_right _ hx)
    · simp only [MIJ', Finset.mem_map, Function.Embedding.coe_subtype] at hx
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
      simp only [Set.mem_diff, Set.mem_univ, true_and] at hy
      exact hy
  -- The products split
  have hK_prod : ∏ i ∈ K, a i = (∏ i ∈ KJ, a i) * (∏ i ∈ KIJ, a i) := by
    rw [← Finset.prod_union]
    · congr 1
      ext x
      simp only [KJ, KIJ, Finset.mem_union, Finset.mem_filter]
      tauto
    · simp only [KJ, KIJ, Finset.disjoint_filter]
      intros x _ hxJ hxnJ
      exact hxnJ hxJ
  -- M = MJ' ∪ MIJ' also splits
  have hM_disj : Disjoint MJ' MIJ' := by
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    simp only [MJ', Finset.mem_map, Function.Embedding.coe_subtype] at hx
    simp only [MIJ', Finset.mem_map, Function.Embedding.coe_subtype] at hy
    obtain ⟨⟨x', hx'⟩, _, hx_eq⟩ := hx
    obtain ⟨⟨y', hy'⟩, _, hy_eq⟩ := hy
    simp only [Set.mem_diff, Set.mem_univ, true_and] at hy'
    rw [← hx_eq, ← hy_eq] at hxy
    simp only at hxy
    rw [hxy] at hx'
    exact hy' hx'
  have hM_prod : ∏ i ∈ MJ' ∪ MIJ', a i = (∏ i ∈ MJ', a i) * (∏ i ∈ MIJ', a i) := by
    exact Finset.prod_union hM_disj
  -- Key: KJ.subtype (· ∈ J) ⊇ MJ as finsets over J
  have hMJ_sub : MJ ⊆ KJ.subtype (· ∈ J) := by
    intro x hx
    rw [Finset.mem_subtype]
    have hx_in_MJ' : (x : I) ∈ MJ' := by
      simp only [MJ', Finset.mem_map, Function.Embedding.coe_subtype]
      exact ⟨x, hx, rfl⟩
    have h := hMJ'_sub_KJ hx_in_MJ'
    simp only [KJ, Finset.mem_filter] at h ⊢
    exact h
  have hMIJ_sub : MIJ ⊆ KIJ.subtype (· ∈ (Set.univ \ J)) := by
    intro x hx
    rw [Finset.mem_subtype]
    have hx_in_MIJ' : (x : I) ∈ MIJ' := by
      simp only [MIJ', Finset.mem_map, Function.Embedding.coe_subtype]
      exact ⟨x, hx, rfl⟩
    have h := hMIJ'_sub_KIJ hx_in_MIJ'
    simp only [KIJ, Finset.mem_filter] at h ⊢
    exact h
  -- Products over KJ and MJ' are equal (as finsets over J)
  have hKJ_eq_subtype : ∏ i ∈ KJ, a i = ∏ i ∈ KJ.subtype (· ∈ J), a i := by
    conv_lhs => rw [show KJ = KJ.filter (· ∈ J) from by ext x; simp [KJ]]
    rw [← Finset.subtype_map (· ∈ J), Finset.prod_map]
    simp only [Function.Embedding.coe_subtype]
  have hKIJ_eq_subtype : ∏ i ∈ KIJ, a i = ∏ i ∈ KIJ.subtype (· ∈ (Set.univ \ J)), a i := by
    conv_lhs => rw [show KIJ = KIJ.filter (· ∈ (Set.univ \ J)) from by
      ext x; simp only [KIJ, Finset.mem_filter, Set.mem_diff, Set.mem_univ, true_and]; tauto]
    rw [← Finset.subtype_map (· ∈ (Set.univ \ J)), Finset.prod_map]
    simp only [Function.Embedding.coe_subtype]
  have hMJ'_eq_subtype : ∏ i ∈ MJ', a i = ∏ i ∈ MJ, a i := by
    simp only [MJ', Finset.prod_map, Function.Embedding.coe_subtype]
  have hMIJ'_eq_subtype : ∏ i ∈ MIJ', a i = ∏ i ∈ MIJ, a i := by
    simp only [MIJ', Finset.prod_map, Function.Embedding.coe_subtype]
  -- Now use the approximator property: for all m ≤ n, the m-th coefficient is determined
  have hJ_approx : ∀ m ≤ n, (∏ i ∈ KJ.subtype (· ∈ J), a i).coeff m = (∏ i ∈ MJ, a i).coeff m := by
    intro m hm
    exact hMJ m hm _ hMJ_sub
  have hIJ_approx : ∀ m ≤ n, (∏ i ∈ KIJ.subtype (· ∈ (Set.univ \ J)), a i).coeff m =
      (∏ i ∈ MIJ, a i).coeff m := by
    intro m hm
    exact hMIJ m hm _ hMIJ_sub
  -- Now we can show the n-th coefficient of the products are equal
  rw [hK_prod, hM_prod, hKJ_eq_subtype, hKIJ_eq_subtype, hMJ'_eq_subtype, hMIJ'_eq_subtype]
  -- The n-th coefficient of a product depends only on coefficients up to n
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ⟨i, j⟩ hij
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  have hi : i ≤ n := by omega
  have hj : j ≤ n := by omega
  rw [hJ_approx i hi, hIJ_approx j hj]

/-- The product over `I` equals the product of subproducts over `J` and `I \ J`.
(Label: prop.fps.union-mulable part (b)) -/
@[path]
private lemma tprod_eq_tprod_mul_tprod_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {J : Set I}
    (ha : PowerSeries.Multipliable a)
    (hJ : PowerSeries.Multipliable (fun i : J => a i))
    (hIJ : PowerSeries.Multipliable (fun i : ↑(Set.univ \ J) => a i)) :
    PowerSeries.tprod a ha = PowerSeries.tprod (fun i : J => a i) hJ * PowerSeries.tprod (fun i : ↑(Set.univ \ J) => a i) hIJ := by
  classical
  ext n
  -- Get x^n-approximators for each subfamily
  obtain ⟨MJ, hMJ⟩ := exists_xn_approximator_path (fun i : J => a i) hJ n
  obtain ⟨MIJ, hMIJ⟩ := exists_xn_approximator_path (fun i : ↑(Set.univ \ J) => a i) hIJ n
  -- Map them to Finset I
  let MJ' : Finset I := MJ.map (Function.Embedding.subtype (· ∈ J))
  let MIJ' : Finset I := MIJ.map (Function.Embedding.subtype (· ∈ (Set.univ \ J)))
  -- M = MJ' ∪ MIJ' determines the coefficient for the full product
  have hM_disj : Disjoint MJ' MIJ' := by
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    simp only [MJ', Finset.mem_map, Function.Embedding.coe_subtype] at hx
    simp only [MIJ', Finset.mem_map, Function.Embedding.coe_subtype] at hy
    obtain ⟨⟨x', hx'⟩, _, hx_eq⟩ := hx
    obtain ⟨⟨y', hy'⟩, _, hy_eq⟩ := hy
    simp only [Set.mem_diff, Set.mem_univ, true_and] at hy'
    rw [← hx_eq, ← hy_eq] at hxy
    simp only at hxy
    rw [hxy] at hx'
    exact hy' hx'
  have hMJ'_eq : ∏ i ∈ MJ', a i = ∏ i ∈ MJ, a i := by
    simp only [MJ', Finset.prod_map, Function.Embedding.coe_subtype]
  have hMIJ'_eq : ∏ i ∈ MIJ', a i = ∏ i ∈ MIJ, a i := by
    simp only [MIJ', Finset.prod_map, Function.Embedding.coe_subtype]
  -- Show MJ' ∪ MIJ' determines the n-th coefficient
  have hM_det : DeterminesCoeffInProd a (MJ' ∪ MIJ') n := by
    intro K hK
    let KJ := K.filter (· ∈ J)
    let KIJ := K.filter (· ∉ J)
    have hMJ'_sub_KJ : MJ' ⊆ KJ := by
      intro x hx
      simp only [KJ, Finset.mem_filter]
      constructor
      · exact hK (Finset.mem_union_left _ hx)
      · simp only [MJ', Finset.mem_map, Function.Embedding.coe_subtype] at hx
        obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
        exact hy
    have hMIJ'_sub_KIJ : MIJ' ⊆ KIJ := by
      intro x hx
      simp only [KIJ, Finset.mem_filter]
      constructor
      · exact hK (Finset.mem_union_right _ hx)
      · simp only [MIJ', Finset.mem_map, Function.Embedding.coe_subtype] at hx
        obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
        simp only [Set.mem_diff, Set.mem_univ, true_and] at hy
        exact hy
    have hK_prod : ∏ i ∈ K, a i = (∏ i ∈ KJ, a i) * (∏ i ∈ KIJ, a i) := by
      rw [← Finset.prod_union]
      · congr 1
        ext x
        simp only [KJ, KIJ, Finset.mem_union, Finset.mem_filter]
        tauto
      · simp only [KJ, KIJ, Finset.disjoint_filter]
        intros x _ hxJ hxnJ
        exact hxnJ hxJ
    have hM_prod : ∏ i ∈ MJ' ∪ MIJ', a i = (∏ i ∈ MJ', a i) * (∏ i ∈ MIJ', a i) := by
      exact Finset.prod_union hM_disj
    have hMJ_sub : MJ ⊆ KJ.subtype (· ∈ J) := by
      intro x hx
      rw [Finset.mem_subtype]
      have hx_in_MJ' : (x : I) ∈ MJ' := by
        simp only [MJ', Finset.mem_map, Function.Embedding.coe_subtype]
        exact ⟨x, hx, rfl⟩
      have h := hMJ'_sub_KJ hx_in_MJ'
      simp only [KJ, Finset.mem_filter] at h ⊢
      exact h
    have hMIJ_sub : MIJ ⊆ KIJ.subtype (· ∈ (Set.univ \ J)) := by
      intro x hx
      rw [Finset.mem_subtype]
      have hx_in_MIJ' : (x : I) ∈ MIJ' := by
        simp only [MIJ', Finset.mem_map, Function.Embedding.coe_subtype]
        exact ⟨x, hx, rfl⟩
      have h := hMIJ'_sub_KIJ hx_in_MIJ'
      simp only [KIJ, Finset.mem_filter] at h ⊢
      exact h
    have hKJ_eq_subtype : ∏ i ∈ KJ, a i = ∏ i ∈ KJ.subtype (· ∈ J), a i := by
      conv_lhs => rw [show KJ = KJ.filter (· ∈ J) from by ext x; simp [KJ]]
      rw [← Finset.subtype_map (· ∈ J), Finset.prod_map]
      simp only [Function.Embedding.coe_subtype]
    have hKIJ_eq_subtype : ∏ i ∈ KIJ, a i = ∏ i ∈ KIJ.subtype (· ∈ (Set.univ \ J)), a i := by
      conv_lhs => rw [show KIJ = KIJ.filter (· ∈ (Set.univ \ J)) from by
        ext x; simp only [KIJ, Finset.mem_filter, Set.mem_diff, Set.mem_univ, true_and]; tauto]
      rw [← Finset.subtype_map (· ∈ (Set.univ \ J)), Finset.prod_map]
      simp only [Function.Embedding.coe_subtype]
    have hJ_approx : ∀ m ≤ n, (∏ i ∈ KJ.subtype (· ∈ J), a i).coeff m = (∏ i ∈ MJ, a i).coeff m := by
      intro m hm
      exact hMJ m hm _ hMJ_sub
    have hIJ_approx : ∀ m ≤ n, (∏ i ∈ KIJ.subtype (· ∈ (Set.univ \ J)), a i).coeff m =
        (∏ i ∈ MIJ, a i).coeff m := by
      intro m hm
      exact hMIJ m hm _ hMIJ_sub
    rw [hK_prod, hM_prod, hKJ_eq_subtype, hKIJ_eq_subtype, hMJ'_eq, hMIJ'_eq]
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ⟨i, j⟩ hij
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hi : i ≤ n := by omega
    have hj : j ≤ n := by omega
    rw [hJ_approx i hi, hIJ_approx j hj]
  -- Now use tprod_coeff_path
  rw [tprod_coeff_path ha hM_det]
  rw [Finset.prod_union hM_disj]
  rw [hMJ'_eq, hMIJ'_eq]
  rw [coeff_mul]
  have hJ_coeff : ∀ m ≤ n, (PowerSeries.tprod (fun i : J => a i) hJ).coeff m = (∏ i ∈ MJ, a i).coeff m := by
    intro m hm
    exact tprod_coeff_path hJ (hMJ m hm)
  have hIJ_coeff : ∀ m ≤ n, (PowerSeries.tprod (fun i : ↑(Set.univ \ J) => a i) hIJ).coeff m =
      (∏ i ∈ MIJ, a i).coeff m := by
    intro m hm
    exact tprod_coeff_path hIJ (hMIJ m hm)
  rw [coeff_mul]
  apply Finset.sum_congr rfl
  intro ⟨i, j⟩ hij
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  have hi : i ≤ n := by omega
  have hj : j ≤ n := by omega
  rw [hJ_coeff i hi, hIJ_coeff j hj]


/-- If `(a_i)` and `(b_i)` are multipliable, then so is `(a_i * b_i)`.
(Label: prop.fps.prod-mulable part (a))

The proof follows the detailed proof in Section sec.details.gf.prod:
1. Get x^n-approximators U and V for families a and b respectively
2. Let M = U ∪ V
3. Show M determines the x^n coefficient for (a_i * b_i)
4. Use the fact that if two pairs of FPS agree up to degree n,
   their products also agree up to degree n -/
@[path]
private lemma multipliable_mul_path {R : Type*} [CommRing R] {I : Type*} {a b : I → PowerSeries R}
    (ha : PowerSeries.Multipliable a) (hb : PowerSeries.Multipliable b) :
    PowerSeries.Multipliable (fun i => a i * b i) := by
  classical
  intro n
  -- Get x^n-approximators for a and b
  obtain ⟨U, hU⟩ := exists_xn_approximator_path a ha n
  obtain ⟨V, hV⟩ := exists_xn_approximator_path b hb n
  -- Let M = U ∪ V
  let M := U ∪ V
  use M
  intro J hJ
  -- We need to show: (∏ i ∈ J, a i * b i).coeff n = (∏ i ∈ M, a i * b i).coeff n
  -- Use the fact that ∏ i ∈ S, a i * b i = (∏ i ∈ S, a i) * (∏ i ∈ S, b i)
  simp only [Finset.prod_mul_distrib]
  -- Now we need: ((∏ J, a) * (∏ J, b)).coeff n = ((∏ M, a) * (∏ M, b)).coeff n
  -- U ⊆ M and V ⊆ M
  have hUM : U ⊆ M := Finset.subset_union_left
  have hVM : V ⊆ M := Finset.subset_union_right
  -- M ⊆ J, so U ⊆ J and V ⊆ J
  have hUJ : U ⊆ J := hUM.trans hJ
  have hVJ : V ⊆ J := hVM.trans hJ
  -- For all m ≤ n: (∏ J, a).coeff m = (∏ M, a).coeff m
  have ha_eq : ∀ m ≤ n, (∏ i ∈ J, a i).coeff m = (∏ i ∈ M, a i).coeff m := by
    intro m hm
    calc (∏ i ∈ J, a i).coeff m
        = (∏ i ∈ U, a i).coeff m := hU m hm J hUJ
      _ = (∏ i ∈ M, a i).coeff m := (hU m hm M hUM).symm
  -- For all m ≤ n: (∏ J, b).coeff m = (∏ M, b).coeff m
  have hb_eq : ∀ m ≤ n, (∏ i ∈ J, b i).coeff m = (∏ i ∈ M, b i).coeff m := by
    intro m hm
    calc (∏ i ∈ J, b i).coeff m
        = (∏ i ∈ V, b i).coeff m := hV m hm J hVJ
      _ = (∏ i ∈ M, b i).coeff m := (hV m hm M hVM).symm
  -- Apply the convolution formula: the n-th coefficient of a product depends only on coefficients up to n
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro ⟨i, j⟩ hij
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  congr 1
  · exact ha_eq i (by omega)
  · exact hb_eq j (by omega)

/-- The product of `(a_i * b_i)` equals the product of products.
(Label: prop.fps.prod-mulable part (b)) -/
@[path]
private lemma tprod_mul_eq_mul_tprod_path {R : Type*} [CommRing R] {I : Type*} {a b : I → PowerSeries R}
    (ha : PowerSeries.Multipliable a) (hb : PowerSeries.Multipliable b)
    (hab : PowerSeries.Multipliable (fun i => a i * b i) := multipliable_mul_path ha hb) :
    PowerSeries.tprod (fun i => a i * b i) hab = PowerSeries.tprod a ha * PowerSeries.tprod b hb := by
  classical
  ext n
  -- Get x^n-approximators for a, b
  obtain ⟨U, hU⟩ := exists_xn_approximator_path a ha n
  obtain ⟨V, hV⟩ := exists_xn_approximator_path b hb n
  -- Let M = U ∪ V
  let M := U ∪ V
  have hUM : U ⊆ M := Finset.subset_union_left
  have hVM : V ⊆ M := Finset.subset_union_right
  -- M is also an x^n-approximator for a and for b (since it contains U and V)
  have hM_a : IsXnApproximator a M n := by
    intro m hm J hMJ
    calc (∏ i ∈ J, a i).coeff m
        = (∏ i ∈ U, a i).coeff m := hU m hm J (hUM.trans hMJ)
      _ = (∏ i ∈ M, a i).coeff m := (hU m hm M hUM).symm
  have hM_b : IsXnApproximator b M n := by
    intro m hm J hMJ
    calc (∏ i ∈ J, b i).coeff m
        = (∏ i ∈ V, b i).coeff m := hV m hm J (hVM.trans hMJ)
      _ = (∏ i ∈ M, b i).coeff m := (hV m hm M hVM).symm
  -- Use the approximator property: tprod's coefficients match the finite product's coefficients
  have ha_eq : ∀ m ≤ n, (PowerSeries.tprod a ha).coeff m = (∏ i ∈ M, a i).coeff m := by
    intro m hm
    exact tprod_coeff_path ha (hM_a m hm)
  have hb_eq : ∀ m ≤ n, (PowerSeries.tprod b hb).coeff m = (∏ i ∈ M, b i).coeff m := by
    intro m hm
    exact tprod_coeff_path hb (hM_b m hm)
  -- For the product (a_i * b_i), M is also an x^n-approximator
  have hM_ab : IsXnApproximator (fun i => a i * b i) M n := by
    intro m hm J hMJ
    simp only [Finset.prod_mul_distrib]
    have ha_J_M : ∀ k ≤ m, (∏ i ∈ J, a i).coeff k = (∏ i ∈ M, a i).coeff k := by
      intro k hk
      exact hM_a k (le_trans hk hm) J hMJ
    have hb_J_M : ∀ k ≤ m, (∏ i ∈ J, b i).coeff k = (∏ i ∈ M, b i).coeff k := by
      intro k hk
      exact hM_b k (le_trans hk hm) J hMJ
    -- The m-th coefficient of a product is ∑_{k=0}^m (coeff k of first) * (coeff (m-k) of second)
    simp only [coeff_mul]
    apply Finset.sum_congr rfl
    intro ⟨k₁, k₂⟩ hk
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hk
    have hk₁ : k₁ ≤ m := by omega
    have hk₂ : k₂ ≤ m := by omega
    rw [ha_J_M k₁ hk₁, hb_J_M k₂ hk₂]
  -- Now compute
  have hab_eq : (PowerSeries.tprod (fun i => a i * b i) hab).coeff n = (∏ i ∈ M, (fun i => a i * b i) i).coeff n :=
    tprod_coeff_path hab (hM_ab n (le_refl n))
  rw [hab_eq]
  simp only [Finset.prod_mul_distrib]
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro ⟨k₁, k₂⟩ hk
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hk
  have hk₁ : k₁ ≤ n := by omega
  have hk₂ : k₂ ≤ n := by omega
  rw [← ha_eq k₁ hk₁, ← hb_eq k₂ hk₂]


/-- If `(a_i)` and `(b_i)` are multipliable and each `b_i` is invertible,
then `(a_i / b_i)` is multipliable.
(Label: prop.fps.div-mulable part (a))

The proof is similar to multipliable_mul_path, using the additional fact that
if two FPS agree up to degree n and both have invertible constant terms,
then their Ring.inverses also agree up to degree n. -/
@[path]
private lemma multipliable_div_path {R : Type*} [CommRing R] {I : Type*} {a b : I → PowerSeries R}
    (ha : PowerSeries.Multipliable a) (hb : PowerSeries.Multipliable b)
    (hb_inv : ∀ i, IsUnit ((b i).coeff 0)) :
    PowerSeries.Multipliable (fun i => a i * Ring.inverse (b i)) := by
  classical
  intro n
  -- Get x^n-approximators for a and b
  obtain ⟨U, hU⟩ := exists_xn_approximator_path a ha n
  obtain ⟨V, hV⟩ := exists_xn_approximator_path b hb n
  -- Let M = U ∪ V
  let M := U ∪ V
  use M
  intro J hJ
  -- We need to show: (∏ i ∈ J, a i * Ring.inverse (b i)).coeff n = (∏ i ∈ M, a i * Ring.inverse (b i)).coeff n
  -- Use the finite product formula (inline proof)
  have hprod_inv : ∀ S : Finset I, (∏ i ∈ S, a i * Ring.inverse (b i)) =
      (∏ i ∈ S, a i) * Ring.inverse (∏ i ∈ S, b i) := by
    intro S
    rw [Finset.prod_mul_distrib]
    congr 1
    induction S using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, Ring.inverse_one]
    | insert x s hxs IH =>
      rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
      rw [Ring.mul_inverse_rev, IH]
      ring
  rw [hprod_inv J, hprod_inv M]
  -- U ⊆ M and V ⊆ M
  have hUM : U ⊆ M := Finset.subset_union_left
  have hVM : V ⊆ M := Finset.subset_union_right
  -- M ⊆ J, so U ⊆ J and V ⊆ J
  have hUJ : U ⊆ J := hUM.trans hJ
  have hVJ : V ⊆ J := hVM.trans hJ
  -- For all m ≤ n: (∏ J, a).coeff m = (∏ M, a).coeff m
  have ha_eq : ∀ m ≤ n, (∏ i ∈ J, a i).coeff m = (∏ i ∈ M, a i).coeff m := by
    intro m hm
    calc (∏ i ∈ J, a i).coeff m
        = (∏ i ∈ U, a i).coeff m := hU m hm J hUJ
      _ = (∏ i ∈ M, a i).coeff m := (hU m hm M hUM).symm
  -- For all m ≤ n: (∏ J, b).coeff m = (∏ M, b).coeff m
  have hb_eq : ∀ m ≤ n, (∏ i ∈ J, b i).coeff m = (∏ i ∈ M, b i).coeff m := by
    intro m hm
    calc (∏ i ∈ J, b i).coeff m
        = (∏ i ∈ V, b i).coeff m := hV m hm J hVJ
      _ = (∏ i ∈ M, b i).coeff m := (hV m hm M hVM).symm
  -- IsUnit conditions for the products (inline proof)
  have hconst_prod : ∀ S : Finset I, constantCoeff (∏ i ∈ S, b i) = ∏ i ∈ S, constantCoeff (b i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert x s hxs IH => simp only [Finset.prod_insert hxs, map_mul, IH]
  have hprod_b_J : IsUnit (constantCoeff (∏ i ∈ J, b i)) := by
    rw [hconst_prod]
    apply Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ => IsUnit.mul) isUnit_one
    intro i _
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hb_inv i
  have hprod_b_M : IsUnit (constantCoeff (∏ i ∈ M, b i)) := by
    rw [hconst_prod]
    apply Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ => IsUnit.mul) isUnit_one
    intro i _
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hb_inv i
  -- For all m ≤ n: (Ring.inverse (∏ J, b)).coeff m = (Ring.inverse (∏ M, b)).coeff m
  -- This follows from the fact that if two FPS agree up to degree n and have invertible
  -- constant terms, their Ring.inverses also agree up to degree n.
  -- The full proof is in coeff_Ring_inverse_eq_of_coeff_eq_path below.
  have hinv_eq : ∀ m ≤ n, (Ring.inverse (∏ i ∈ J, b i)).coeff m = (Ring.inverse (∏ i ∈ M, b i)).coeff m := by
    -- First, show Ring.inverse equals invOfUnit for units
    have hφ_eq : Ring.inverse (∏ i ∈ J, b i) = invOfUnit (∏ i ∈ J, b i) hprod_b_J.unit := by
      have hφ_unit : IsUnit (∏ i ∈ J, b i) := isUnit_iff_constantCoeff.mpr hprod_b_J
      have hmul : (∏ i ∈ J, b i) * invOfUnit (∏ i ∈ J, b i) hprod_b_J.unit = 1 := by
        apply mul_invOfUnit; simp [IsUnit.unit_spec]
      calc Ring.inverse (∏ i ∈ J, b i) = Ring.inverse (∏ i ∈ J, b i) * 1 := (mul_one _).symm
        _ = Ring.inverse (∏ i ∈ J, b i) * ((∏ i ∈ J, b i) * invOfUnit (∏ i ∈ J, b i) hprod_b_J.unit) := by rw [hmul]
        _ = (Ring.inverse (∏ i ∈ J, b i) * (∏ i ∈ J, b i)) * invOfUnit (∏ i ∈ J, b i) hprod_b_J.unit := by ring
        _ = 1 * invOfUnit (∏ i ∈ J, b i) hprod_b_J.unit := by rw [Ring.inverse_mul_cancel (∏ i ∈ J, b i) hφ_unit]
        _ = invOfUnit (∏ i ∈ J, b i) hprod_b_J.unit := one_mul _
    have hψ_eq : Ring.inverse (∏ i ∈ M, b i) = invOfUnit (∏ i ∈ M, b i) hprod_b_M.unit := by
      have hψ_unit : IsUnit (∏ i ∈ M, b i) := isUnit_iff_constantCoeff.mpr hprod_b_M
      have hmul : (∏ i ∈ M, b i) * invOfUnit (∏ i ∈ M, b i) hprod_b_M.unit = 1 := by
        apply mul_invOfUnit; simp [IsUnit.unit_spec]
      calc Ring.inverse (∏ i ∈ M, b i) = Ring.inverse (∏ i ∈ M, b i) * 1 := (mul_one _).symm
        _ = Ring.inverse (∏ i ∈ M, b i) * ((∏ i ∈ M, b i) * invOfUnit (∏ i ∈ M, b i) hprod_b_M.unit) := by rw [hmul]
        _ = (Ring.inverse (∏ i ∈ M, b i) * (∏ i ∈ M, b i)) * invOfUnit (∏ i ∈ M, b i) hprod_b_M.unit := by ring
        _ = 1 * invOfUnit (∏ i ∈ M, b i) hprod_b_M.unit := by rw [Ring.inverse_mul_cancel (∏ i ∈ M, b i) hψ_unit]
        _ = invOfUnit (∏ i ∈ M, b i) hprod_b_M.unit := one_mul _
    rw [hφ_eq, hψ_eq]
    -- Now prove the units are equal
    have huv : (hprod_b_J.unit : R) = hprod_b_M.unit := by
      simp only [IsUnit.unit_spec]
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
      exact hb_eq 0 (Nat.zero_le n)
    -- Now prove coefficients of invOfUnit agree using strong induction
    intro m hm
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      cases m with
      | zero =>
        rw [coeff_invOfUnit, coeff_invOfUnit, if_pos rfl, if_pos rfl]
        have huv' : hprod_b_J.unit⁻¹ = hprod_b_M.unit⁻¹ := by
          apply Units.ext
          show (hprod_b_J.unit⁻¹ : Rˣ).val = (hprod_b_M.unit⁻¹ : Rˣ).val
          calc (hprod_b_J.unit⁻¹ : Rˣ).val = Ring.inverse hprod_b_J.unit.val := (Ring.inverse_unit hprod_b_J.unit).symm
            _ = Ring.inverse hprod_b_M.unit.val := by rw [huv]
            _ = (hprod_b_M.unit⁻¹ : Rˣ).val := Ring.inverse_unit hprod_b_M.unit
        rw [huv']
      | succ k =>
        rw [coeff_invOfUnit, coeff_invOfUnit, if_neg (Nat.succ_ne_zero k), if_neg (Nat.succ_ne_zero k)]
        have huv' : hprod_b_J.unit⁻¹ = hprod_b_M.unit⁻¹ := by
          apply Units.ext
          show (hprod_b_J.unit⁻¹ : Rˣ).val = (hprod_b_M.unit⁻¹ : Rˣ).val
          calc (hprod_b_J.unit⁻¹ : Rˣ).val = Ring.inverse hprod_b_J.unit.val := (Ring.inverse_unit hprod_b_J.unit).symm
            _ = Ring.inverse hprod_b_M.unit.val := by rw [huv]
            _ = (hprod_b_M.unit⁻¹ : Rˣ).val := Ring.inverse_unit hprod_b_M.unit
        rw [huv']
        congr 1
        apply Finset.sum_congr rfl
        intro ⟨i, j⟩ hij
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        split_ifs with hj
        · congr 1
          · exact hb_eq i (by omega)
          · exact ih j hj (by omega)
        · rfl
  -- Apply the convolution formula: the n-th coefficient of a product depends only on coefficients up to n
  simp only [coeff_mul]
  apply Finset.sum_congr rfl
  intro ⟨i, j⟩ hij
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  congr 1
  · exact ha_eq i (by omega)
  · exact hinv_eq j (by omega)

/-- Key fact: for finite products, inverse distributes (for commutative rings). -/
@[path]
private lemma finset_prod_inverse_path {R : Type*} [CommRing R] [DecidableEq I] {M : Finset I} {b : I → PowerSeries R} :
    Ring.inverse (∏ i ∈ M, b i) = ∏ i ∈ M, Ring.inverse (b i) := by
  induction M using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Ring.inverse_one]
  | insert x s hxs IH =>
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
    rw [Ring.mul_inverse_rev, IH]
    ring

/-- For finite products with multiplication by inverses. -/
@[path]
private lemma finset_prod_mul_inverse_path {R : Type*} [CommRing R] [DecidableEq I] {M : Finset I} {a b : I → PowerSeries R} :
    (∏ i ∈ M, a i * Ring.inverse (b i)) = (∏ i ∈ M, a i) * Ring.inverse (∏ i ∈ M, b i) := by
  rw [Finset.prod_mul_distrib, finset_prod_inverse_path]

/-- If two power series agree up to degree n and have invertible constant terms,
then their Ring.inverses also agree up to degree n. -/
@[path]
private lemma coeff_invOfUnit_eq_of_coeff_eq_path {R : Type*} [CommRing R] {φ ψ : R⟦X⟧} {u : Rˣ} {v : Rˣ} (n : ℕ)
    (huv : (u : R) = v)
    (hφψ : ∀ m ≤ n, φ.coeff m = ψ.coeff m) :
    ∀ m ≤ n, (invOfUnit φ u).coeff m = (invOfUnit ψ v).coeff m := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      rw [coeff_invOfUnit, coeff_invOfUnit, if_pos rfl, if_pos rfl]
      have : u⁻¹ = v⁻¹ := by
        apply Units.ext
        show (u⁻¹ : Rˣ).val = (v⁻¹ : Rˣ).val
        calc (u⁻¹ : Rˣ).val = Ring.inverse u.val := (Ring.inverse_unit u).symm
          _ = Ring.inverse v.val := by rw [huv]
          _ = (v⁻¹ : Rˣ).val := Ring.inverse_unit v
      rw [this]
    | succ k =>
      rw [coeff_invOfUnit, coeff_invOfUnit, if_neg (Nat.succ_ne_zero k), if_neg (Nat.succ_ne_zero k)]
      have huv' : u⁻¹ = v⁻¹ := by
        apply Units.ext
        show (u⁻¹ : Rˣ).val = (v⁻¹ : Rˣ).val
        calc (u⁻¹ : Rˣ).val = Ring.inverse u.val := (Ring.inverse_unit u).symm
          _ = Ring.inverse v.val := by rw [huv]
          _ = (v⁻¹ : Rˣ).val := Ring.inverse_unit v
      rw [huv']
      congr 1
      apply Finset.sum_congr rfl
      intro ⟨i, j⟩ hij
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      split_ifs with hj
      · congr 1
        · exact hφψ i (by omega)
        · exact ih j hj (by omega)
      · rfl

/-- Corollary for Ring.inverse: if power series agree up to degree n, their inverses do too. -/
@[path]
private lemma coeff_Ring_inverse_eq_of_coeff_eq_path {R : Type*} [CommRing R] {φ ψ : R⟦X⟧} (n : ℕ)
    (hφ : IsUnit (constantCoeff φ))
    (hψ : IsUnit (constantCoeff ψ))
    (hφψ : ∀ m ≤ n, φ.coeff m = ψ.coeff m) :
    ∀ m ≤ n, (Ring.inverse φ).coeff m = (Ring.inverse ψ).coeff m := by
  have hφ_eq : Ring.inverse φ = invOfUnit φ hφ.unit := by
    have hφ_unit : IsUnit φ := isUnit_iff_constantCoeff.mpr hφ
    have hmul : φ * invOfUnit φ hφ.unit = 1 := by apply mul_invOfUnit; simp [IsUnit.unit_spec]
    calc Ring.inverse φ = Ring.inverse φ * 1 := (mul_one _).symm
      _ = Ring.inverse φ * (φ * invOfUnit φ hφ.unit) := by rw [hmul]
      _ = Ring.inverse φ * φ * invOfUnit φ hφ.unit := by ring
      _ = 1 * invOfUnit φ hφ.unit := by rw [Ring.inverse_mul_cancel φ hφ_unit]
      _ = invOfUnit φ hφ.unit := one_mul _
  have hψ_eq : Ring.inverse ψ = invOfUnit ψ hψ.unit := by
    have hψ_unit : IsUnit ψ := isUnit_iff_constantCoeff.mpr hψ
    have hmul : ψ * invOfUnit ψ hψ.unit = 1 := by apply mul_invOfUnit; simp [IsUnit.unit_spec]
    calc Ring.inverse ψ = Ring.inverse ψ * 1 := (mul_one _).symm
      _ = Ring.inverse ψ * (ψ * invOfUnit ψ hψ.unit) := by rw [hmul]
      _ = Ring.inverse ψ * ψ * invOfUnit ψ hψ.unit := by ring
      _ = 1 * invOfUnit ψ hψ.unit := by rw [Ring.inverse_mul_cancel ψ hψ_unit]
      _ = invOfUnit ψ hψ.unit := one_mul _
  rw [hφ_eq, hψ_eq]
  have huv : (hφ.unit : R) = hψ.unit := by
    simp only [IsUnit.unit_spec]
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
    exact hφψ 0 (Nat.zero_le n)
  exact coeff_invOfUnit_eq_of_coeff_eq_path n huv hφψ

/-- Coefficients of products agree if factors agree up to that degree. -/
@[path]
private lemma coeff_mul_eq_of_coeff_eq'_path {R : Type*} [CommRing R] {φ₁ φ₂ ψ₁ ψ₂ : R⟦X⟧} (n : ℕ)
    (h₁ : ∀ m ≤ n, φ₁.coeff m = ψ₁.coeff m)
    (h₂ : ∀ m ≤ n, φ₂.coeff m = ψ₂.coeff m) :
    ∀ m ≤ n, (φ₁ * φ₂).coeff m = (ψ₁ * ψ₂).coeff m := by
  intro m hm
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ⟨i, j⟩ hij
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  congr 1
  · exact h₁ i (by omega)
  · exact h₂ j (by omega)

/-- Constant coefficient of finite product. -/
@[path]
private lemma constantCoeff_prod_path {R : Type*} [CommRing R] [DecidableEq I] {M : Finset I} {c : I → PowerSeries R} :
    constantCoeff (∏ i ∈ M, c i) = ∏ i ∈ M, constantCoeff (c i) := by
  induction M using Finset.induction_on with
  | empty => simp
  | insert x s hxs IH => simp only [Finset.prod_insert hxs, map_mul, IH]

/-- IsUnit of constant coefficient of finite product. -/
@[path]
private lemma isUnit_constantCoeff_prod_path {R : Type*} [CommRing R] [DecidableEq I] {M : Finset I} {c : I → PowerSeries R}
    (h : ∀ i ∈ M, IsUnit (constantCoeff (c i))) :
    IsUnit (constantCoeff (∏ i ∈ M, c i)) := by
  rw [constantCoeff_prod_path]
  induction M using Finset.induction_on with
  | empty => simp
  | insert x s hxs IH =>
    rw [Finset.prod_insert hxs]
    exact IsUnit.mul (h x (Finset.mem_insert_self x s)) (IH (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The product of `(a_i / b_i)` equals the quotient of products.
(Label: prop.fps.div-mulable part (b)) -/
@[path]
private lemma tprod_div_eq_div_tprod_path {R : Type*} [CommRing R] {I : Type*} {a b : I → PowerSeries R}
    (ha : PowerSeries.Multipliable a) (hb : PowerSeries.Multipliable b)
    (hb_inv : ∀ i, IsUnit ((b i).coeff 0))
    (hab : PowerSeries.Multipliable (fun i => a i * Ring.inverse (b i)) := multipliable_div_path ha hb hb_inv) :
    PowerSeries.tprod (fun i => a i * Ring.inverse (b i)) hab =
    PowerSeries.tprod a ha * Ring.inverse (PowerSeries.tprod b hb) := by
  classical
  ext n
  -- Use x^n-approximators to get finite sets that determine all coefficients up to n
  obtain ⟨Ma, hMa⟩ := exists_xn_approximator_path a ha n
  obtain ⟨Mb, hMb⟩ := exists_xn_approximator_path b hb n
  obtain ⟨Mab, hMab⟩ := exists_xn_approximator_path (fun i => a i * Ring.inverse (b i)) hab n
  -- Take the union
  let M := Ma ∪ Mb ∪ Mab
  have hMa' : Ma ⊆ M := Finset.subset_union_left.trans Finset.subset_union_left
  have hMb' : Mb ⊆ M := Finset.subset_union_right.trans Finset.subset_union_left
  have hMab' : Mab ⊆ M := Finset.subset_union_right
  -- M is an approximator for all three families
  have hM_a : IsXnApproximator a M n := fun m hm J hJ =>
    (hMa m hm J (hMa'.trans hJ)).trans (hMa m hm M hMa').symm
  have hM_b : IsXnApproximator b M n := fun m hm J hJ =>
    (hMb m hm J (hMb'.trans hJ)).trans (hMb m hm M hMb').symm
  have hM_ab : IsXnApproximator (fun i => a i * Ring.inverse (b i)) M n := fun m hm J hJ =>
    (hMab m hm J (hMab'.trans hJ)).trans (hMab m hm M hMab').symm
  -- The LHS coefficient
  rw [tprod_coeff_path hab (hM_ab n (le_refl n))]
  -- Apply the finite product formula
  rw [finset_prod_mul_inverse_path]
  -- Get coefficient agreement for all m ≤ n
  have ha_eq : ∀ m ≤ n, (∏ i ∈ M, a i).coeff m = (PowerSeries.tprod a ha).coeff m :=
    fun m hm => (tprod_coeff_path ha (hM_a m hm)).symm
  have hb_eq : ∀ m ≤ n, (∏ i ∈ M, b i).coeff m = (PowerSeries.tprod b hb).coeff m :=
    fun m hm => (tprod_coeff_path hb (hM_b m hm)).symm
  -- IsUnit conditions
  have hprod_b : IsUnit (constantCoeff (∏ i ∈ M, b i)) := by
    apply isUnit_constantCoeff_prod_path
    intro i _; rw [← coeff_zero_eq_constantCoeff_apply]; exact hb_inv i
  have htprod_b : IsUnit (constantCoeff (PowerSeries.tprod b hb)) := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← hb_eq 0 (Nat.zero_le n), coeff_zero_eq_constantCoeff_apply]
    exact hprod_b
  -- Inverse coefficient agreement
  have hinv_eq : ∀ m ≤ n, (Ring.inverse (∏ i ∈ M, b i)).coeff m = (Ring.inverse (PowerSeries.tprod b hb)).coeff m :=
    coeff_Ring_inverse_eq_of_coeff_eq_path n hprod_b htprod_b hb_eq
  -- Final step: use product coefficient lemma
  exact coeff_mul_eq_of_coeff_eq'_path n ha_eq hinv_eq n (le_refl n)


/-- Helper: finite product of invertible FPS is invertible. -/
@[path]
private lemma isUnit_coeff_zero_prod_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {M : Finset I}
    (h : ∀ i ∈ M, IsUnit ((a i).coeff 0)) :
    IsUnit ((∏ i ∈ M, a i).coeff 0) := by
  classical
  simp only [coeff_zero_eq_constantCoeff, map_prod]
  induction M using Finset.induction_on with
  | empty => simp
  | insert j s' hj ih =>
    rw [Finset.prod_insert hj]
    have h1 : IsUnit (constantCoeff (a j)) := by
      simp only [← coeff_zero_eq_constantCoeff]
      exact h j (Finset.mem_insert_self j s')
    have h2 : IsUnit (∏ x ∈ s', constantCoeff (a x)) := by
      apply ih
      intro i hi
      exact h i (Finset.mem_insert_of_mem hi)
    exact h1.mul h2

/-- Helper: isUnit implies invertible as FPS. -/
@[path]
private lemma isUnit_prod_of_forall_isUnit_coeff_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {M : Finset I}
    (h : ∀ i ∈ M, IsUnit ((a i).coeff 0)) :
    IsUnit (∏ i ∈ M, a i) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff]
  exact isUnit_coeff_zero_prod_path h

/-- Helper: if M determines coefficient n, then any superset also determines it. -/
@[path]
private lemma DeterminesCoeffInProd_superset'_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {M N : Finset I} {n : ℕ}
    (hM : DeterminesCoeffInProd a M n) (hMN : M ⊆ N) :
    DeterminesCoeffInProd a N n := by
  intro J hNJ
  have hMJ : M ⊆ J := hMN.trans hNJ
  calc (∏ i ∈ J, a i).coeff n = (∏ i ∈ M, a i).coeff n := hM J hMJ
    _ = (∏ i ∈ N, a i).coeff n := (hM N hMN).symm

/-- Helper: if M determines coefficient n for the full family,
then for any supersets K₁, K₂ of M, (∏ K₁).coeff n = (∏ K₂).coeff n. -/
@[path]
private lemma coeff_eq_of_both_contain_determining_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {M K₁ K₂ : Finset I} {n : ℕ}
    (hM : DeterminesCoeffInProd a M n) (hMK₁ : M ⊆ K₁) (hMK₂ : M ⊆ K₂) :
    (∏ i ∈ K₁, a i).coeff n = (∏ i ∈ K₂, a i).coeff n := by
  calc (∏ i ∈ K₁, a i).coeff n = (∏ i ∈ M, a i).coeff n := hM K₁ hMK₁
    _ = (∏ i ∈ K₂, a i).coeff n := (hM K₂ hMK₂).symm

/-- Helper: if (A * P).coeff m = (B * P).coeff m for all m ≤ n and P.coeff 0 is a unit,
then A.coeff m = B.coeff m for all m ≤ n. This is useful for "canceling" a common factor
when comparing products that differ only in one fiber. -/
@[path]
private lemma coeff_eq_of_mul_eq_unit_path {R : Type*} [CommRing R] {A B P : PowerSeries R} {n : ℕ}
    (hP : IsUnit (P.coeff 0))
    (h : ∀ m ≤ n, (A * P).coeff m = (B * P).coeff m) :
    ∀ m ≤ n, A.coeff m = B.coeff m := by
  obtain ⟨u, hu⟩ := hP
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ k ih =>
    have hk : k ≤ n := hm
    have hsk := h k hk
    simp only [coeff_mul] at hsk
    -- The sums over p.2 > 0 are equal by IH
    have hrest : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun p => 0 < p.2), A.coeff p.1 * P.coeff p.2 =
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun p => 0 < p.2), B.coeff p.1 * P.coeff p.2 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp1 : p.1 < k := by omega
      rw [ih p.1 hp1 (le_trans (le_of_lt hp1) hk)]
    -- Split the sums
    have hsplit : ∀ (C : PowerSeries R),
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, C.coeff p.1 * P.coeff p.2 =
        C.coeff k * P.coeff 0 +
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun p => 0 < p.2), C.coeff p.1 * P.coeff p.2 := by
      intro C
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal k) (fun p => 0 < p.2), add_comm]
      congr 1
      -- The sum over p.2 = 0 is just the (k, 0) term
      have h1 : (Finset.HasAntidiagonal.antidiagonal k).filter (fun p => ¬ 0 < p.2) = {(k, 0)} := by
        ext p
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, not_lt, Nat.le_zero,
          Finset.mem_singleton]
        constructor
        · intro ⟨hp, hj⟩; ext <;> simp [hj] at hp ⊢; omega
        · intro hp; simp [hp]
      rw [h1]
      simp
    rw [hsplit A, hsplit B, hrest] at hsk
    have heq : A.coeff k * P.coeff 0 = B.coeff k * P.coeff 0 := add_right_cancel hsk
    rw [← hu] at heq
    -- Use that u is a unit to cancel
    have this : A.coeff k * u = B.coeff k * u := heq
    calc A.coeff k = A.coeff k * 1 := by ring
      _ = A.coeff k * (u * u⁻¹) := by rw [Units.mul_inv]
      _ = A.coeff k * u * u⁻¹ := by ring
      _ = B.coeff k * u * u⁻¹ := by rw [this]
      _ = B.coeff k * (u * u⁻¹) := by ring
      _ = B.coeff k * 1 := by rw [Units.mul_inv]
      _ = B.coeff k := by ring

/-- Key lemma: If U is an x^n-approximator for the full family, and all FPS are invertible,
then U ∩ J is an x^n-approximator for the subfamily J.
This is Lemma lem.fps.prods-mulable-subfams-appr from the tex source.
The invertibility assumption is essential for this lemma. -/
@[path]
private lemma isXnApproximator_inter_subfamily_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R}
    {U : Finset I} {n : ℕ}
    (hU : IsXnApproximator a U n)
    (ha_inv : ∀ i, IsUnit ((a i).coeff 0))
    (J : Set I) :
    IsXnApproximator (fun i : J => a i) 
      (U.preimage (Subtype.val) (Subtype.val_injective.injOn)) n := by
  classical
  intro m hm K hK
  let U_J : Finset J := U.preimage (Subtype.val) (Subtype.val_injective.injOn)
  let K_I : Finset I := K.map ⟨Subtype.val, Subtype.val_injective⟩
  let U_J_I : Finset I := U_J.map ⟨Subtype.val, Subtype.val_injective⟩
  
  have hK_eq : ∏ i ∈ K, a i = ∏ i ∈ K_I, a i := by simp only [K_I, Finset.prod_map]; rfl
  have hU_J_eq : ∏ i ∈ U_J, a i = ∏ i ∈ U_J_I, a i := by simp only [U_J_I, Finset.prod_map]; rfl
  
  rw [hK_eq, hU_J_eq]
  
  have hU_J_I_eq : U_J_I = U.filter (· ∈ J) := by
    ext x
    simp only [U_J_I, U_J, Finset.mem_map, Finset.mem_preimage, Finset.mem_filter]
    constructor
    · intro ⟨j, hj, hjeq⟩; subst hjeq; exact ⟨hj, j.property⟩
    · intro ⟨hxU, hxJ⟩; exact ⟨⟨x, hxJ⟩, hxU, rfl⟩
  
  have hK_I_sub_J : ∀ x ∈ K_I, x ∈ J := by
    intro x hx
    simp only [K_I, Finset.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact j.property
  
  have hU_J_sub_K : U_J_I ⊆ K_I := by
    intro x hx
    simp only [U_J_I, K_I, Finset.mem_map] at hx ⊢
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨j, hK hj, rfl⟩
  
  have h_sdiff_eq : U \ K_I = U \ U_J_I := by
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · intro ⟨hxU, hxK⟩
      refine ⟨hxU, fun hxUJ => hxK ?_⟩
      exact hU_J_sub_K hxUJ
    · intro ⟨hxU, hxUJ⟩
      refine ⟨hxU, fun hxK => hxUJ ?_⟩
      rw [hU_J_I_eq, Finset.mem_filter]
      exact ⟨hxU, hK_I_sub_J x hxK⟩
  
  have hP_eq : ∏ i ∈ U \ K_I, a i = ∏ i ∈ U \ U_J_I, a i := by rw [h_sdiff_eq]
  
  have hP_unit : IsUnit ((∏ i ∈ U \ K_I, a i).coeff 0) := 
    isUnit_coeff_zero_prod_path (fun i _ => ha_inv i)
  
  have h_eq_all : ∀ k ≤ n, ((∏ i ∈ K_I, a i) * (∏ i ∈ U \ K_I, a i)).coeff k =
      ((∏ i ∈ U_J_I, a i) * (∏ i ∈ U \ K_I, a i)).coeff k := by
    intro k hk
    have hM_decomp : K_I ∪ U = K_I ∪ (U \ K_I) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have hM'_decomp : U_J_I ∪ U = U_J_I ∪ (U \ U_J_I) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have hM_disj : Disjoint K_I (U \ K_I) := Finset.disjoint_sdiff
    have hM'_disj : Disjoint U_J_I (U \ U_J_I) := Finset.disjoint_sdiff
    have hM_prod : ∏ i ∈ K_I ∪ U, a i = (∏ i ∈ K_I, a i) * (∏ i ∈ U \ K_I, a i) := by
      rw [hM_decomp, Finset.prod_union hM_disj]
    have hM'_prod : ∏ i ∈ U_J_I ∪ U, a i = (∏ i ∈ U_J_I, a i) * (∏ i ∈ U \ U_J_I, a i) := by
      rw [hM'_decomp, Finset.prod_union hM'_disj]
    have hM_eq : (∏ i ∈ K_I ∪ U, a i).coeff k = (∏ i ∈ U, a i).coeff k := 
      hU k hk (K_I ∪ U) Finset.subset_union_right
    have hM'_eq : (∏ i ∈ U_J_I ∪ U, a i).coeff k = (∏ i ∈ U, a i).coeff k := 
      hU k hk (U_J_I ∪ U) Finset.subset_union_right
    rw [hM_prod] at hM_eq
    rw [hM'_prod, ← hP_eq] at hM'_eq
    rw [hM_eq, ← hM'_eq]
  
  exact coeff_eq_of_mul_eq_unit_path hP_unit h_eq_all m hm

/-- If `(a_i)_{i ∈ I}` is a multipliable family of invertible FPS, then any
subfamily is also multipliable.
(Label: prop.fps.prods-mulable-subfams) -/
@[path]
private lemma multipliable_subfamily_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R}
    (ha : PowerSeries.Multipliable a)
    (ha_inv : ∀ i, IsUnit ((a i).coeff 0))
    (J : Set I) :
    PowerSeries.Multipliable (fun i : J => a i) := by
  classical
  intro n
  -- Get determining sets for coefficients 0, 1, ..., n and take their union
  choose M_k hM_k using fun k => ha k
  let M := Finset.biUnion (Finset.range (n + 1)) M_k

  -- M determines all coefficients up to n
  have hM_all : ∀ k ≤ n, DeterminesCoeffInProd a M k := by
    intro k hk
    apply DeterminesCoeffInProd_superset'_path (hM_k k)
    intro x hx
    simp only [M, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨k, Nat.lt_succ_of_le hk, hx⟩

  -- The determining set for the subfamily is the intersection with J
  let M_J : Finset J := M.preimage (Subtype.val) (Subtype.val_injective.injOn)
  use M_J
  intro N hMN

  -- Convert N and M_J to Finsets of I
  let N_I : Finset I := N.map ⟨Subtype.val, Subtype.val_injective⟩
  let M_J_I : Finset I := M_J.map ⟨Subtype.val, Subtype.val_injective⟩

  have hN_eq : ∏ i ∈ N, a i = ∏ i ∈ N_I, a i := by simp only [N_I, Finset.prod_map]; rfl
  have hMJ_eq : ∏ i ∈ M_J, a i = ∏ i ∈ M_J_I, a i := by simp only [M_J_I, Finset.prod_map]; rfl

  rw [hN_eq, hMJ_eq]

  -- Let K = M ∪ N_I, K' = M ∪ M_J_I (both contain M)
  let K := M ∪ N_I
  let K' := M ∪ M_J_I
  have hMK : M ⊆ K := Finset.subset_union_left
  have hMK' : M ⊆ K' := Finset.subset_union_left

  -- Decompose K and K'
  have hK_decomp : K = N_I ∪ (M \ N_I) := by ext x; simp only [K, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hK'_decomp : K' = M_J_I ∪ (M \ M_J_I) := by ext x; simp only [K', Finset.mem_union, Finset.mem_sdiff]; tauto

  have hK_disj : Disjoint N_I (M \ N_I) := Finset.disjoint_sdiff
  have hK'_disj : Disjoint M_J_I (M \ M_J_I) := Finset.disjoint_sdiff

  have hK_prod : ∏ i ∈ K, a i = (∏ i ∈ N_I, a i) * (∏ i ∈ M \ N_I, a i) := by
    rw [hK_decomp, Finset.prod_union hK_disj]

  have hK'_prod : ∏ i ∈ K', a i = (∏ i ∈ M_J_I, a i) * (∏ i ∈ M \ M_J_I, a i) := by
    rw [hK'_decomp, Finset.prod_union hK'_disj]

  -- M_J_I ⊆ N_I (since M_J ⊆ N)
  have hMJ_sub_N : M_J_I ⊆ N_I := by
    intro x hx
    simp only [M_J_I, N_I, Finset.mem_map] at hx ⊢
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨j, hMN hj, rfl⟩

  -- M_J_I = M ∩ J (as finsets of I)
  have hMJ_I_eq : M_J_I = M.filter (· ∈ J) := by
    ext x
    simp only [M_J_I, M_J, Finset.mem_map, Finset.mem_preimage, Finset.mem_filter]
    constructor
    · intro ⟨j, hj, hjeq⟩; subst hjeq; exact ⟨hj, j.property⟩
    · intro ⟨hxM, hxJ⟩; exact ⟨⟨x, hxJ⟩, hxM, rfl⟩

  -- N_I ⊆ J (all elements of N_I come from J)
  have hN_I_sub_J : ∀ x ∈ N_I, x ∈ J := by
    intro x hx
    simp only [N_I, Finset.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact j.property

  -- Key: M \ N_I = M \ M_J_I
  have h_sdiff_eq : M \ N_I = M \ M_J_I := by
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · intro ⟨hxM, hxN⟩; exact ⟨hxM, fun hxMJ => hxN (hMJ_sub_N hxMJ)⟩
    · intro ⟨hxM, hxMJ⟩
      refine ⟨hxM, fun hxN => hxMJ ?_⟩
      rw [hMJ_I_eq, Finset.mem_filter]
      exact ⟨hxM, hN_I_sub_J x hxN⟩

  -- The complement product is invertible
  have h_compl_unit : IsUnit (∏ i ∈ M \ N_I, a i) :=
    isUnit_prod_of_forall_isUnit_coeff_path (fun i _ => ha_inv i)

  obtain ⟨u, hu⟩ := h_compl_unit

  -- Express products in terms of K, K' and u
  have hN_I_eq : ∏ i ∈ N_I, a i = (∏ i ∈ K, a i) * ↑u⁻¹ := by
    have h1 : (∏ i ∈ N_I, a i) * ↑u = ∏ i ∈ K, a i := by rw [hK_prod, ← hu]
    have h2 : ↑u * ↑u⁻¹ = (1 : PowerSeries R) := Units.mul_inv u
    calc ∏ i ∈ N_I, a i
        = (∏ i ∈ N_I, a i) * 1 := by ring
      _ = (∏ i ∈ N_I, a i) * (↑u * ↑u⁻¹) := by rw [h2]
      _ = ((∏ i ∈ N_I, a i) * ↑u) * ↑u⁻¹ := by ring
      _ = (∏ i ∈ K, a i) * ↑u⁻¹ := by rw [h1]

  have hMJ_I_eq' : ∏ i ∈ M_J_I, a i = (∏ i ∈ K', a i) * ↑u⁻¹ := by
    have h1 : (∏ i ∈ M_J_I, a i) * ↑u = ∏ i ∈ K', a i := by
      rw [hK'_prod, ← h_sdiff_eq, ← hu]
    have h2 : ↑u * ↑u⁻¹ = (1 : PowerSeries R) := Units.mul_inv u
    calc ∏ i ∈ M_J_I, a i
        = (∏ i ∈ M_J_I, a i) * 1 := by ring
      _ = (∏ i ∈ M_J_I, a i) * (↑u * ↑u⁻¹) := by rw [h2]
      _ = ((∏ i ∈ M_J_I, a i) * ↑u) * ↑u⁻¹ := by ring
      _ = (∏ i ∈ K', a i) * ↑u⁻¹ := by rw [h1]

  -- Final step: both have the same n-th coefficient
  rw [hN_I_eq, hMJ_I_eq']
  simp only [coeff_mul]
  -- The sums are equal because for each (i, j) with i + j = n:
  -- (∏ K).coeff i = (∏ K').coeff i (since both contain M which determines all coeffs up to n)
  apply Finset.sum_congr rfl
  intro ⟨i, j⟩ hij
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  congr 1
  -- (∏ K).coeff i = (∏ K').coeff i follows from hM_all since i ≤ n
  have hi_le_n : i ≤ n := by omega
  exact coeff_eq_of_both_contain_determining_path (hM_all i hi_le_n) hMK hMK'


/-- Reindexing a multipliable family via a bijection preserves multipliability.
(Label: prop.fps.prods-mulable-rules.reindex) -/
@[path]
private lemma multipliable_reindex_path {R : Type*} [CommRing R] {S T : Type*} {f : S → T} (hf : Function.Bijective f)
    {a : T → PowerSeries R} (ha : PowerSeries.Multipliable a) :
    PowerSeries.Multipliable (a ∘ f) := by
  intro n
  -- Get the determining set for a
  obtain ⟨M_T, hM_T⟩ := ha n
  -- Use preimage of M_T as our determining set
  let e := Equiv.ofBijective f hf
  let M_S := M_T.preimage f (hf.injective.injOn)
  use M_S
  intro J_S hJ_S
  -- Image of J_S under f
  let J_T := J_S.map ⟨f, hf.injective⟩
  -- Show M_T ⊆ J_T
  have h_subset : M_T ⊆ J_T := by
    intro t ht
    rw [Finset.mem_map]
    have : f (e.symm t) = t := Equiv.apply_symm_apply e t
    use e.symm t
    constructor
    · apply hJ_S
      simp only [Finset.mem_preimage, M_S]
      rw [this]
      exact ht
    · exact this
  -- Use the fact that M_T determines the coefficient
  have h1 : (∏ i ∈ J_T, a i).coeff n = (∏ i ∈ M_T, a i).coeff n := hM_T J_T h_subset
  -- Relate products over J_S and J_T
  have h2 : ∏ s ∈ J_S, (a ∘ f) s = ∏ t ∈ J_T, a t := by
    simp only [Function.comp_apply, J_T]
    rw [Finset.prod_map]
    rfl
  -- Relate products over M_S and M_T
  have h3 : ∏ s ∈ M_S, (a ∘ f) s = ∏ t ∈ M_T, a t := by
    simp only [Function.comp_apply, M_S]
    rw [Finset.prod_preimage_of_bij]
    -- Need to prove Set.BijOn f (f ⁻¹' ↑M_T) ↑M_T
    constructor
    · -- MapsTo
      intro s hs
      exact hs
    · constructor
      · -- InjOn
        exact hf.injective.injOn
      · -- SurjOn
        intro t ht
        use e.symm t
        constructor
        · rw [Set.mem_preimage]
          have : f (e.symm t) = t := Equiv.apply_symm_apply e t
          rw [this]
          exact ht
        · exact Equiv.apply_symm_apply e t
  rw [h2, h3, h1]

/-- Reindexing a multipliable family via a bijection preserves the product.
(Label: prop.fps.prods-mulable-rules.reindex) -/
@[path]
private lemma tprod_reindex_path {R : Type*} [CommRing R] {S T : Type*} {f : S → T} (hf : Function.Bijective f)
    {a : T → PowerSeries R} (ha : PowerSeries.Multipliable a)
    (haf : PowerSeries.Multipliable (a ∘ f) := multipliable_reindex_path hf ha) :
    PowerSeries.tprod (a ∘ f) haf = PowerSeries.tprod a ha := by
  classical
  ext n
  -- Get a determining set for a
  obtain ⟨M, hM⟩ := ha n
  -- The preimage is a determining set for a ∘ f
  have hM_preimage : DeterminesCoeffInProd (a ∘ f) (M.preimage f hf.injective.injOn) n := by
    intro J hJ
    have h1 : ∏ i ∈ M.preimage f hf.injective.injOn, (a ∘ f) i = ∏ i ∈ M, a i := by
      simp only [Function.comp_apply]
      apply Finset.prod_preimage f M hf.injective.injOn
      intro t _ ht
      exact (ht (hf.surjective t)).elim
    have h2 : ∏ i ∈ J, (a ∘ f) i = ∏ i ∈ J.image f, a i := by
      rw [Finset.prod_image]
      · simp only [Function.comp_apply]
      · exact fun _ _ _ _ h => hf.injective h
    rw [h2, h1]
    apply hM
    intro t ht
    rw [Finset.mem_image]
    obtain ⟨s, hs⟩ := hf.surjective t
    use s
    constructor
    · apply hJ
      rw [Finset.mem_preimage, hs]
      exact ht
    · exact hs
  -- Use tprod_coeff_path
  rw [tprod_coeff_path haf hM_preimage, tprod_coeff_path ha hM]
  -- Now show the finite products are equal
  simp only [Function.comp_apply]
  congr 1
  apply Finset.prod_preimage f M hf.injective.injOn
  intro t _ ht
  exact (ht (hf.surjective t)).elim


/-- The family of subproducts indexed by fibers is multipliable.
(Label: prop.fps.prods-mulable-rules.SW1)

This theorem proves that if a family `(a_s)_{s ∈ S}` of power series is multipliable,
and each fiber `{s : f s = w}` gives a multipliable subfamily, then the family of
fiber products `(tprod_{s : f s = w} a_s)_{w ∈ W}` is also multipliable.

**Note:** The TeX source proof uses Lemma lem.fps.prods-mulable-subfams-appr which
requires invertibility. This Lean proof uses a different approach that avoids the
invertibility assumption: instead of showing each fiber's PowerSeries.tprod is x^n-equivalent to 1
(which requires invertibility to "cancel" other fibers), we directly relate the outer
product to the full product via unions of fiber approximators. -/
@[path]
private lemma multipliable_prod_fibers_path {R : Type*} [CommRing R] {S W : Type*} {f : S → W} {a : S → PowerSeries R}
    (ha : PowerSeries.Multipliable a)
    (ha_fibers : ∀ w : W, PowerSeries.Multipliable (fun s : {s : S // f s = w} => a s)) :
    PowerSeries.Multipliable (fun w : W => PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)) := by
  classical
  intro n
  -- Get an x^n-approximator U for the full product
  obtain ⟨U, hU⟩ := exists_xn_approximator_path a ha n
  -- The image f(U) is our candidate for the outer product
  let W_U := U.image f
  use W_U
  intro J hJ
  -- Key lemma: if two families agree on coefficients up to n, their products agree on coeff ≤ n.
  have prod_coeff_eq_of_coeff_eq : ∀ (T : Finset W)
      (t t' : W → PowerSeries R) (m : ℕ) (_ : m ≤ n),
      (∀ i ∈ T, ∀ k ≤ n, (t i).coeff k = (t' i).coeff k) →
      (∏ i ∈ T, t i).coeff m = (∏ i ∈ T, t' i).coeff m := by
    intro T t t' m hm h
    revert hm h
    induction T using Finset.induction_on generalizing m with
    | empty => intro _ _; simp
    | insert x s hxs ih =>
      intro hm h
      rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
      have hx : ∀ k ≤ n, (t x).coeff k = (t' x).coeff k := fun k hk =>
        h x (Finset.mem_insert_self x s) k hk
      have hs : ∀ i ∈ s, ∀ k ≤ n, (t i).coeff k = (t' i).coeff k := fun i hi k hk =>
        h i (Finset.mem_insert_of_mem hi) k hk
      simp only [coeff_mul]
      apply Finset.sum_congr rfl
      intro ⟨i, j⟩ hij
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [hx i (by omega), ih j (by omega) hs]
  -- For each w, get an x^n-approximator for fiber w that contains U ∩ fiber(w)
  have h_get_approx : ∀ w, ∃ M_w : Finset {s : S // f s = w},
      IsXnApproximator (fun s : {s : S // f s = w} => a s) M_w n ∧
      (U.filter (fun s => f s = w)).subtype (fun s => f s = w) ⊆ M_w := by
    intro w
    obtain ⟨M₀, hM₀⟩ := exists_xn_approximator_path (fun s : {s : S // f s = w} => a s) (ha_fibers w) n
    let fiberU := (U.filter (fun s => f s = w)).subtype (fun s => f s = w)
    use M₀ ∪ fiberU
    exact ⟨isXnApproximator_superset_path hM₀ Finset.subset_union_left, Finset.subset_union_right⟩
  choose M_w hM_w using h_get_approx
  -- PowerSeries.tprod(fiber w) and ∏_{s ∈ M_w w} a(s) agree on all coefficients up to n
  have h_tprod_eq : ∀ w, ∀ m ≤ n,
      (PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)).coeff m =
      (∏ s ∈ M_w w, a s).coeff m := fun w m hm => tprod_coeff_path (ha_fibers w) ((hM_w w).1 m hm)
  -- The union ⋃_{w ∈ W_U} (M_w w) contains U
  have h_union_contains_U : U ⊆ W_U.biUnion (fun w => (M_w w).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro s hs
    simp only [Finset.mem_biUnion, Finset.mem_map]
    use f s
    constructor
    · exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    · refine ⟨⟨s, rfl⟩, ?_, rfl⟩
      apply (hM_w (f s)).2
      simp only [Finset.mem_subtype, Finset.mem_filter]
      exact ⟨hs, trivial⟩
  have h_union_J_contains_U : U ⊆ J.biUnion (fun w => (M_w w).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro s hs
    have h := h_union_contains_U hs
    simp only [Finset.mem_biUnion] at h ⊢
    obtain ⟨w, hw, hs'⟩ := h
    exact ⟨w, hJ hw, hs'⟩
  -- Key step: relate product of tprods to product over S
  have h_prod_eq : ∀ T : Finset W,
      (∏ w ∈ T, PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)).coeff n =
      (∏ w ∈ T, ∏ s ∈ M_w w, a s).coeff n := by
    intro T
    apply prod_coeff_eq_of_coeff_eq T _ _ n (le_refl n)
    intro w _ m hm
    exact h_tprod_eq w m hm
  -- Disjoint union: fibers are disjoint
  have h_fibers_disjoint : ∀ w₁ w₂ : W, w₁ ≠ w₂ →
      Disjoint ((M_w w₁).map ⟨Subtype.val, Subtype.val_injective⟩)
               ((M_w w₂).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro w₁ w₂ hne
    simp only [Finset.disjoint_iff_ne, Finset.mem_map]
    intro s₁ ⟨⟨_, h1⟩, _, rfl⟩ s₂ ⟨⟨_, h2⟩, _, rfl⟩ heq
    subst heq
    exact hne (h1.symm.trans h2)
  have h_prod_biUnion : ∀ T : Finset W,
      (∏ w ∈ T, ∏ s ∈ M_w w, a s) =
      ∏ s ∈ T.biUnion (fun w => (M_w w).map ⟨Subtype.val, Subtype.val_injective⟩), a s := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert w T' hw ih =>
      rw [Finset.prod_insert hw, ih]
      rw [Finset.biUnion_insert]
      rw [Finset.prod_union]
      · congr 1
        rw [Finset.prod_map]
        rfl
      · simp only [Finset.disjoint_biUnion_right]
        intro w' hw'
        exact h_fibers_disjoint w w' (ne_of_mem_of_not_mem hw' hw).symm
  -- Now combine everything
  rw [h_prod_eq J, h_prod_biUnion J]
  rw [h_prod_eq W_U, h_prod_biUnion W_U]
  rw [hU n (le_refl n) _ h_union_J_contains_U]
  rw [hU n (le_refl n) _ h_union_contains_U]

/-- The family of subproducts indexed by fibers is multipliable (invertible case).
(Label: prop.fps.prods-mulable-rules.SW1)

This is a version of `multipliable_prod_fibers_path` with an invertibility assumption that
enables a complete proof. The tex source proof implicitly uses invertibility through
Lemma `lem.fps.prods-mulable-subfams-appr`.

When all FPS in the family have unit constant term, we can use `coeff_eq_of_mul_eq_unit_path`
to cancel common factors and relate fiber products. -/
@[path]
private lemma multipliable_prod_fibers_inv_path {R : Type*} [CommRing R] {S W : Type*} {f : S → W} {a : S → PowerSeries R}
    (ha : PowerSeries.Multipliable a)
    (ha_inv : ∀ s, IsUnit ((a s).coeff 0))
    (ha_fibers : ∀ w : W, PowerSeries.Multipliable (fun s : {s : S // f s = w} => a s)
      := fun w => multipliable_subfamily_path ha ha_inv {s | f s = w}) :
    PowerSeries.Multipliable (fun w : W => PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)) := by
  classical
  intro n
  -- Get an x^n-approximator U for the full product
  obtain ⟨U, hU⟩ := exists_xn_approximator_path a ha n
  -- The image f(U) is our candidate for the outer product
  let W_U := U.image f
  use W_U
  intro J hJ
  -- Key helper: if b is x^n-equivalent to 1, then (a * b).coeff m = a.coeff m for all m ≤ n
  have coeff_mul_xn_equiv_one : ∀ {a b : PowerSeries R},
      (∀ m ≤ n, b.coeff m = (1 : PowerSeries R).coeff m) →
      ∀ m ≤ n, (a * b).coeff m = a.coeff m := by
    intro a b hb m hm
    have hb0 : b.coeff 0 = 1 := by simpa using hb 0 (Nat.zero_le n)
    have hbk : ∀ k, 1 ≤ k → k ≤ m → b.coeff k = 0 := by
      intro k hk1 hkm
      have := hb k (le_trans hkm hm)
      simp only [coeff_one] at this
      split_ifs at this with h
      · exact absurd h (Nat.one_le_iff_ne_zero.mp hk1)
      · exact this
    simp only [coeff_mul]
    conv_rhs => rw [← mul_one (a.coeff m), ← hb0]
    rw [Finset.sum_eq_single (m, 0)]
    · intro p hp hne
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨i, j⟩ := p
      by_cases hj0 : j = 0
      · subst hj0; simp at hp; simp [hp] at hne
      · have hj_pos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        rw [hbk j hj_pos (by omega)]; ring
    · intro hne; simp at hne
  -- The fiber of U over w
  let fiberFinset : (w : W) → Finset {s : S // f s = w} := fun w =>
    (U.filter (fun s => f s = w)).subtype (fun s => f s = w)
  -- For each w, fiberFinset w determines the first n+1 coefficients for the fiber product
  -- Key insight: use the full product approximator and invertibility to cancel other fibers.
  have h_fiber_determines : ∀ w : W, ∀ m ≤ n,
      DeterminesCoeffInProd (fun s : {s : S // f s = w} => a s) (fiberFinset w) m := by
    intro w m hm K hK
    -- Embed K into S
    let K' : Finset S := K.map ⟨Subtype.val, Subtype.val_injective⟩
    -- K' only contains elements mapping to w
    have hK'_fiber : ∀ s ∈ K', f s = w := fun s hs => by
      simp only [K', Finset.mem_map] at hs
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := hs
      exact ht
    -- K' ⊇ U.filter (f s = w) since K ⊇ fiberFinset w
    have hK'_contains : U.filter (fun s => f s = w) ⊆ K' := by
      intro s hs
      simp only [Finset.mem_filter] at hs
      have hmem : (⟨s, hs.2⟩ : {s : S // f s = w}) ∈ fiberFinset w := by
        simp only [fiberFinset, Finset.mem_subtype, Finset.mem_filter]
        exact hs
      simp only [K', Finset.mem_map]
      exact ⟨⟨s, hs.2⟩, hK hmem, rfl⟩
    -- The product over K equals the product over K' (reindexing)
    have h_prod_K_K' : ∏ s ∈ K, a s = ∏ s ∈ K', a s := by
      apply Finset.prod_bij (fun s _ => s.val)
      · intro s hs
        simp only [K', Finset.mem_map]
        exact ⟨s, hs, rfl⟩
      · intro s₁ _ s₂ _ h; exact Subtype.val_injective h
      · intro s hs
        simp only [K', Finset.mem_map] at hs
        obtain ⟨t, ht, rfl⟩ := hs
        exact ⟨t, ht, rfl⟩
      · intro s _; rfl
    -- Similarly for fiberFinset w
    have h_prod_fiber : ∏ s ∈ fiberFinset w, a s = ∏ s ∈ U.filter (fun s => f s = w), a s := by
      apply Finset.prod_bij (fun s _ => s.val)
      · intro s hs
        simp only [fiberFinset, Finset.mem_subtype, Finset.mem_filter] at hs
        exact Finset.mem_filter.mpr hs
      · intro s₁ _ s₂ _ h; exact Subtype.val_injective h
      · intro s hs
        simp only [Finset.mem_filter] at hs
        refine ⟨⟨s, hs.2⟩, ?_, rfl⟩
        simp only [fiberFinset, Finset.mem_subtype, Finset.mem_filter]
        exact hs
      · intro s _; rfl
    rw [h_prod_K_K', h_prod_fiber]
    -- Now we need: (∏ K').coeff m = (∏ U.filter w).coeff m
    -- Strategy: decompose the full product by fibers and use cancellation
    let U_w := U.filter (fun s => f s = w)
    let U_other := U.filter (fun s => f s ≠ w)
    -- U = U_w ∪ U_other (disjoint)
    have hU_decomp : U = U_w ∪ U_other := by
      ext s
      simp only [U_w, U_other, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hs; by_cases hfs : f s = w <;> [left; right] <;> exact ⟨hs, by assumption⟩
      · intro h; rcases h with ⟨hs, _⟩ | ⟨hs, _⟩ <;> exact hs
    have hU_disj : Disjoint U_w U_other := by
      simp only [U_w, U_other, Finset.disjoint_filter]
      intro s _ h1 h2; exact h2 h1
    -- K' ∪ U_other contains U (since K' ⊇ U_w)
    have hK'_U_other_contains_U : U ⊆ K' ∪ U_other := by
      rw [hU_decomp]
      intro s hs
      simp only [Finset.mem_union] at hs ⊢
      rcases hs with hs | hs
      · left; exact hK'_contains hs
      · right; exact hs
    -- K' and U_other are disjoint (K' maps to w, U_other doesn't)
    have hK'_U_other_disj : Disjoint K' U_other := by
      simp only [Finset.disjoint_iff_ne]
      intro s₁ hs₁ s₂ hs₂
      have h1 := hK'_fiber s₁ hs₁
      simp only [U_other, Finset.mem_filter] at hs₂
      intro heq; subst heq; exact hs₂.2 h1
    -- Decompose products
    have h_prod_K'_U_other : ∏ s ∈ K' ∪ U_other, a s = (∏ s ∈ K', a s) * (∏ s ∈ U_other, a s) :=
      Finset.prod_union hK'_U_other_disj
    have h_prod_U_decomp : ∏ s ∈ U, a s = (∏ s ∈ U_w, a s) * (∏ s ∈ U_other, a s) := by
      rw [hU_decomp, Finset.prod_union hU_disj]
    -- The product over U_other has unit constant term
    have h_U_other_unit : IsUnit ((∏ s ∈ U_other, a s).coeff 0) :=
      isUnit_coeff_zero_prod_path (fun i _ => ha_inv i)
    -- Use coeff_eq_of_mul_eq_unit_path to cancel (∏ U_other)
    have h_coeff_eq : ∀ k ≤ n, ((∏ s ∈ K', a s) * (∏ s ∈ U_other, a s)).coeff k =
        ((∏ s ∈ U_w, a s) * (∏ s ∈ U_other, a s)).coeff k := by
      intro k hk
      calc ((∏ s ∈ K', a s) * (∏ s ∈ U_other, a s)).coeff k
        _ = (∏ s ∈ K' ∪ U_other, a s).coeff k := by rw [h_prod_K'_U_other]
        _ = (∏ s ∈ U, a s).coeff k := hU k hk (K' ∪ U_other) hK'_U_other_contains_U
        _ = ((∏ s ∈ U_w, a s) * (∏ s ∈ U_other, a s)).coeff k := by rw [h_prod_U_decomp]
    exact coeff_eq_of_mul_eq_unit_path h_U_other_unit h_coeff_eq m hm
  -- For each w, tprod_w has the same first n+1 coeffs as the finite product
  have h_tprod_approx : ∀ w : W, ∀ m ≤ n,
      (PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)).coeff m =
      (∏ s ∈ fiberFinset w, a s).coeff m := by
    intro w m hm
    exact tprod_coeff_path (ha_fibers w) (h_fiber_determines w m hm)
  -- For w ∉ W_U, fiberFinset w = ∅
  have h_empty : ∀ w ∉ W_U, fiberFinset w = ∅ := by
    intro w hw
    simp only [fiberFinset, Finset.subtype_eq_empty]
    intro s hs heq
    rw [Finset.mem_filter] at heq
    exact hw (Finset.mem_image.mpr ⟨s, heq.1, hs⟩)
  -- For w ∉ W_U, tprod_w is x^n-equivalent to 1
  have h_one : ∀ w ∉ W_U, ∀ m ≤ n,
      (PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)).coeff m =
      (1 : PowerSeries R).coeff m := by
    intro w hw m hm
    rw [h_tprod_approx w m hm, h_empty w hw]; simp
  -- Split J = W_U ∪ (J \ W_U)
  have hJ_split : J = W_U ∪ (J \ W_U) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hx; by_cases hxU : x ∈ W_U <;> [left; right] <;> [exact hxU; exact ⟨hx, hxU⟩]
    · intro hx; rcases hx with hx | ⟨hx, _⟩ <;> [exact hJ hx; exact hx]
  rw [hJ_split, Finset.prod_union (Finset.disjoint_sdiff)]
  -- The product over J \ W_U is x^n-equivalent to 1
  have h_prod_one : ∀ m ≤ n, (∏ w ∈ J \ W_U,
      PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)).coeff m =
      (1 : PowerSeries R).coeff m := by
    intro m hm
    have aux : ∀ T : Finset W, T ⊆ J \ W_U → ∀ k ≤ n,
        (∏ w ∈ T, PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)).coeff k =
        (1 : PowerSeries R).coeff k := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => intro k _; simp
      | insert x s hxs hrec =>
        intro k hk
        rw [Finset.prod_insert hxs]
        have hx_in : x ∈ J \ W_U := hT (Finset.mem_insert_self x s)
        have hs_sub : s ⊆ J \ W_U := fun y hy => hT (Finset.mem_insert_of_mem hy)
        have hrec' := hrec hs_sub
        rw [coeff_mul_xn_equiv_one hrec' k hk]
        exact h_one x (Finset.mem_sdiff.mp hx_in).2 k hk
    exact aux (J \ W_U) (Finset.Subset.refl _) m hm
  exact coeff_mul_xn_equiv_one h_prod_one n (le_refl n)

/-- A multipliable product can be broken into subproducts indexed by a map.
(Label: prop.fps.prods-mulable-rules.SW1)

This theorem states that if `(a_s)_{s ∈ S}` is a multipliable family of FPS, then the infinite
product can be computed by first grouping elements by their image under `f : S → W`, computing
the infinite product within each fiber, and then taking the infinite product of those results.

**Proof approach:** Rather than trying to show that `U ∩ fiber(w)` determines the coefficient
in the fiber product (which requires invertibility to "cancel" other fibers), we use proper
approximators `M_w` for each fiber from `ha_fibers`, and relate everything through the full
product approximator. This approach follows `multipliable_prod_fibers_path`. -/
@[path]
private lemma tprod_eq_tprod_fibers_path {R : Type*} [CommRing R] {S W : Type*} {f : S → W} {a : S → PowerSeries R}
    (ha : PowerSeries.Multipliable a)
    (ha_fibers : ∀ w : W, PowerSeries.Multipliable (fun s : {s : S // f s = w} => a s))
    (ha_outer : PowerSeries.Multipliable (fun w : W => PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w))
      := multipliable_prod_fibers_path ha ha_fibers) :
    PowerSeries.tprod a ha = PowerSeries.tprod (fun w : W => PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w))
      ha_outer := by
  classical
  -- Extensionality: suffices to show coefficients are equal
  ext n
  -- Get an x^n-approximator U for the full product
  obtain ⟨U, hU⟩ := exists_xn_approximator_path a ha n
  -- The image f(U) serves as an approximator for the outer product
  let W_U := U.image f
  -- The fiber of U over w (as a finset of the subtype)
  let fiberFinset : (w : W) → Finset {s : S // f s = w} := fun w =>
    (U.filter (fun s => f s = w)).subtype (fun s => f s = w)
  -- Key insight: Use proper approximators M_w from ha_fibers instead of fiberFinset w.
  -- This avoids the invertibility requirement of the tex proof.
  -- For each w, get an x^n-approximator for fiber w that contains fiberFinset w
  have h_get_approx : ∀ w, ∃ M_w : Finset {s : S // f s = w},
      IsXnApproximator (fun s : {s : S // f s = w} => a s) M_w n ∧
      fiberFinset w ⊆ M_w := by
    intro w
    obtain ⟨M₀, hM₀⟩ := exists_xn_approximator_path (fun s : {s : S // f s = w} => a s) (ha_fibers w) n
    use M₀ ∪ fiberFinset w
    exact ⟨isXnApproximator_superset_path hM₀ Finset.subset_union_left, Finset.subset_union_right⟩
  choose M_w hM_w using h_get_approx
  -- PowerSeries.tprod(fiber w) and ∏_{s ∈ M_w w} a(s) agree on all coefficients up to n
  have h_tprod_eq : ∀ w, ∀ m ≤ n,
      (PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)).coeff m =
      (∏ s ∈ M_w w, a s).coeff m := fun w m hm => tprod_coeff_path (ha_fibers w) ((hM_w w).1 m hm)
  -- Helper: products preserve coefficient equality on first n+1 coefficients
  have prod_coeff_eq_of_coeff_eq : ∀ (T : Finset W)
      (t t' : W → PowerSeries R) (m : ℕ) (_ : m ≤ n),
      (∀ i ∈ T, ∀ k ≤ n, (t i).coeff k = (t' i).coeff k) →
      (∏ i ∈ T, t i).coeff m = (∏ i ∈ T, t' i).coeff m := by
    intro T t t' m hm h
    revert hm h
    induction T using Finset.induction_on generalizing m with
    | empty => intro _ _; simp
    | insert x s hxs ih =>
      intro hm h
      rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
      have hx : ∀ k ≤ n, (t x).coeff k = (t' x).coeff k := fun k hk =>
        h x (Finset.mem_insert_self x s) k hk
      have hs : ∀ i ∈ s, ∀ k ≤ n, (t i).coeff k = (t' i).coeff k := fun i hi k hk =>
        h i (Finset.mem_insert_of_mem hi) k hk
      simp only [coeff_mul]
      apply Finset.sum_congr rfl
      intro ⟨i, j⟩ hij
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [hx i (by omega), ih j (by omega) hs]
  -- The union ⋃_{w ∈ W_U} (M_w w) contains U
  have h_union_contains_U : U ⊆ W_U.biUnion (fun w => (M_w w).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro s hs
    simp only [Finset.mem_biUnion, Finset.mem_map]
    use f s
    constructor
    · exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    · refine ⟨⟨s, rfl⟩, ?_, rfl⟩
      apply (hM_w (f s)).2
      simp only [fiberFinset, Finset.mem_subtype, Finset.mem_filter]
      exact ⟨hs, trivial⟩
  -- Key step: relate product of tprods to product over S
  have h_prod_eq : ∀ T : Finset W,
      (∏ w ∈ T, PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)).coeff n =
      (∏ w ∈ T, ∏ s ∈ M_w w, a s).coeff n := by
    intro T
    apply prod_coeff_eq_of_coeff_eq T _ _ n (le_refl n)
    intro w _ m hm
    exact h_tprod_eq w m hm
  -- Disjoint union: fibers are disjoint
  have h_fibers_disjoint : ∀ w₁ w₂ : W, w₁ ≠ w₂ →
      Disjoint ((M_w w₁).map ⟨Subtype.val, Subtype.val_injective⟩)
               ((M_w w₂).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro w₁ w₂ hne
    simp only [Finset.disjoint_iff_ne, Finset.mem_map]
    intro s₁ ⟨⟨_, h1⟩, _, rfl⟩ s₂ ⟨⟨_, h2⟩, _, rfl⟩ heq
    subst heq
    exact hne (h1.symm.trans h2)
  have h_prod_biUnion : ∀ T : Finset W,
      (∏ w ∈ T, ∏ s ∈ M_w w, a s) =
      ∏ s ∈ T.biUnion (fun w => (M_w w).map ⟨Subtype.val, Subtype.val_injective⟩), a s := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert w T' hw ih =>
      rw [Finset.prod_insert hw, ih]
      rw [Finset.biUnion_insert]
      rw [Finset.prod_union]
      · congr 1
        rw [Finset.prod_map]
        rfl
      · simp only [Finset.disjoint_biUnion_right]
        intro w' hw'
        exact h_fibers_disjoint w w' (ne_of_mem_of_not_mem hw' hw).symm
  -- W_U determines the outer coefficient
  have hW_U_det : DeterminesCoeffInProd
      (fun w : W => PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)) W_U n := by
    intro J hJ
    have h_union_J_contains_U : U ⊆ J.biUnion (fun w => (M_w w).map ⟨Subtype.val, Subtype.val_injective⟩) := by
      intro s hs
      have h := h_union_contains_U hs
      simp only [Finset.mem_biUnion] at h ⊢
      obtain ⟨w, hw, hs'⟩ := h
      exact ⟨w, hJ hw, hs'⟩
    rw [h_prod_eq J, h_prod_biUnion J]
    rw [h_prod_eq W_U, h_prod_biUnion W_U]
    rw [hU n (le_refl n) _ h_union_J_contains_U]
    rw [hU n (le_refl n) _ h_union_contains_U]
  -- Now combine everything
  rw [tprod_coeff_path ha (hU n (le_refl n))]
  rw [tprod_coeff_path ha_outer hW_U_det]
  rw [h_prod_eq W_U, h_prod_biUnion W_U]
  exact (hU n (le_refl n) _ h_union_contains_U).symm

/-- A multipliable product can be broken into subproducts indexed by a map (invertible case).
(Label: prop.fps.prods-mulable-rules.SW1)

This is a version of `tprod_eq_tprod_fibers_path` with an invertibility assumption that
enables a complete proof. The tex source proof implicitly uses invertibility through
Lemma `lem.fps.prods-mulable-subfams-appr`.

When all FPS in the family have unit constant term, we can use `coeff_eq_of_mul_eq_unit_path`
to cancel common factors and relate fiber products. -/
@[path]
private lemma tprod_eq_tprod_fibers_inv_path {R : Type*} [CommRing R] {S W : Type*} {f : S → W} {a : S → PowerSeries R}
    (ha : PowerSeries.Multipliable a)
    (ha_inv : ∀ s, IsUnit ((a s).coeff 0))
    (ha_fibers : ∀ w : W, PowerSeries.Multipliable (fun s : {s : S // f s = w} => a s)
      := fun w => multipliable_subfamily_path ha ha_inv {s | f s = w})
    (ha_outer : PowerSeries.Multipliable (fun w : W => PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w))
      := multipliable_prod_fibers_inv_path ha ha_inv ha_fibers) :
    PowerSeries.tprod a ha = PowerSeries.tprod (fun w : W => PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w))
      ha_outer := by
  classical
  -- Extensionality: suffices to show coefficients are equal
  ext n
  -- Get an x^n-approximator U for the full product
  obtain ⟨U, hU⟩ := exists_xn_approximator_path a ha n
  -- The image f(U) serves as an approximator for the outer product
  let W_U := U.image f
  -- Key helper: if b is x^n-equivalent to 1, then (a * b).coeff m = a.coeff m for all m ≤ n
  have coeff_mul_xn_equiv_one : ∀ {a b : PowerSeries R},
      (∀ m ≤ n, b.coeff m = (1 : PowerSeries R).coeff m) →
      ∀ m ≤ n, (a * b).coeff m = a.coeff m := by
    intro a b hb m hm
    have hb0 : b.coeff 0 = 1 := by simpa using hb 0 (Nat.zero_le n)
    have hbk : ∀ k, 1 ≤ k → k ≤ m → b.coeff k = 0 := by
      intro k hk1 hkm
      have := hb k (le_trans hkm hm)
      simp only [coeff_one] at this
      split_ifs at this with h
      · exact absurd h (Nat.one_le_iff_ne_zero.mp hk1)
      · exact this
    simp only [coeff_mul]
    conv_rhs => rw [← mul_one (a.coeff m), ← hb0]
    rw [Finset.sum_eq_single (m, 0)]
    · intro p hp hne
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨i, j⟩ := p
      by_cases hj0 : j = 0
      · subst hj0; simp at hp; simp [hp] at hne
      · have hj_pos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        rw [hbk j hj_pos (by omega)]; ring
    · intro hne; simp at hne
  -- The fiber of U over w (as a finset of the subtype)
  let fiberFinset : (w : W) → Finset {s : S // f s = w} := fun w =>
    (U.filter (fun s => f s = w)).subtype (fun s => f s = w)
  -- For w ∉ W_U, fiberFinset w = ∅
  have h_empty : ∀ w ∉ W_U, fiberFinset w = ∅ := by
    intro w hw
    simp only [fiberFinset, Finset.subtype_eq_empty]
    intro s hs heq
    rw [Finset.mem_filter] at heq
    exact hw (Finset.mem_image.mpr ⟨s, heq.1, hs⟩)
  -- For w ∉ W_U, the fiber product is 1
  have h_fiber_empty : ∀ w ∉ W_U, ∏ s ∈ fiberFinset w, a s = 1 := by
    intro w hw; rw [h_empty w hw]; simp
  -- The finite product over U.filter (f s = w) equals the product over fiberFinset w
  have h_fiber_prod_eq : ∀ w, ∏ s ∈ U.filter (fun s => f s = w), a s = ∏ s ∈ fiberFinset w, a s := by
    intro w
    apply Finset.prod_bij (fun s hs => ⟨s, (Finset.mem_filter.mp hs).2⟩)
    · intro s hs
      simp only [fiberFinset, Finset.mem_subtype, Finset.mem_filter]
      exact Finset.mem_filter.mp hs
    · intro s₁ hs₁ s₂ hs₂ heq
      exact congrArg Subtype.val heq
    · intro ⟨s, hs⟩ hs_mem
      simp only [fiberFinset, Finset.mem_subtype, Finset.mem_filter] at hs_mem
      exact ⟨s, Finset.mem_filter.mpr ⟨hs_mem.1, hs⟩, rfl⟩
    · intro s hs; rfl
  -- For each w, fiberFinset w determines the first n+1 coefficients for the fiber product
  have h_fiber_determines : ∀ w : W, ∀ m ≤ n,
      DeterminesCoeffInProd (fun s : {s : S // f s = w} => a s) (fiberFinset w) m := by
    intro w m hm K hK
    -- Embed K into S
    let K' : Finset S := K.map ⟨Subtype.val, Subtype.val_injective⟩
    -- K' contains exactly elements mapping to w
    have hK'_fiber : ∀ s ∈ K', f s = w := fun s hs => by
      simp only [K', Finset.mem_map] at hs
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := hs
      exact ht
    -- K' ⊇ U.filter (f s = w) since K ⊇ fiberFinset w
    have hK'_contains : U.filter (fun s => f s = w) ⊆ K' := by
      intro s hs
      simp only [Finset.mem_filter] at hs
      have hmem : (⟨s, hs.2⟩ : {s : S // f s = w}) ∈ fiberFinset w := by
        simp only [fiberFinset, Finset.mem_subtype, Finset.mem_filter]
        exact hs
      simp only [K', Finset.mem_map]
      exact ⟨⟨s, hs.2⟩, hK hmem, rfl⟩
    -- The product over K equals the product over K' (reindexing)
    have h_prod_K_K' : ∏ s ∈ K, a s = ∏ s ∈ K', a s := by
      apply Finset.prod_bij (fun s _ => s.val)
      · intro s hs
        simp only [K', Finset.mem_map]
        exact ⟨s, hs, rfl⟩
      · intro s₁ _ s₂ _ h; exact Subtype.val_injective h
      · intro s hs
        simp only [K', Finset.mem_map] at hs
        obtain ⟨t, ht, rfl⟩ := hs
        exact ⟨t, ht, rfl⟩
      · intro s _; rfl
    -- Similarly for fiberFinset w
    have h_prod_fiber : ∏ s ∈ fiberFinset w, a s = ∏ s ∈ U.filter (fun s => f s = w), a s := by
      apply Finset.prod_bij (fun s _ => s.val)
      · intro s hs
        simp only [fiberFinset, Finset.mem_subtype, Finset.mem_filter] at hs
        exact Finset.mem_filter.mpr hs
      · intro s₁ _ s₂ _ h; exact Subtype.val_injective h
      · intro s hs
        simp only [Finset.mem_filter] at hs
        refine ⟨⟨s, hs.2⟩, ?_, rfl⟩
        simp only [fiberFinset, Finset.mem_subtype, Finset.mem_filter]
        exact hs
      · intro s _; rfl
    rw [h_prod_K_K', h_prod_fiber]
    -- Now we need: (∏ K').coeff m = (∏ U.filter w).coeff m
    -- Strategy: decompose the full product by fibers and use cancellation
    let U_w := U.filter (fun s => f s = w)
    let U_other := U.filter (fun s => f s ≠ w)
    -- U = U_w ∪ U_other (disjoint)
    have hU_decomp : U = U_w ∪ U_other := by
      ext s
      simp only [U_w, U_other, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hs; by_cases hfs : f s = w <;> [left; right] <;> exact ⟨hs, by assumption⟩
      · intro h; rcases h with ⟨hs, _⟩ | ⟨hs, _⟩ <;> exact hs
    have hU_disj : Disjoint U_w U_other := by
      simp only [U_w, U_other, Finset.disjoint_filter]
      intro s _ h1 h2; exact h2 h1
    -- K' ∪ U_other contains U (since K' ⊇ U_w)
    have hK'_U_other_contains_U : U ⊆ K' ∪ U_other := by
      rw [hU_decomp]
      intro s hs
      simp only [Finset.mem_union] at hs ⊢
      rcases hs with hs | hs
      · left; exact hK'_contains hs
      · right; exact hs
    -- K' and U_other are disjoint (K' maps to w, U_other doesn't)
    have hK'_U_other_disj : Disjoint K' U_other := by
      simp only [Finset.disjoint_iff_ne]
      intro s₁ hs₁ s₂ hs₂
      have h1 := hK'_fiber s₁ hs₁
      simp only [U_other, Finset.mem_filter] at hs₂
      intro heq; subst heq; exact hs₂.2 h1
    -- Decompose products
    have h_prod_K'_U_other : ∏ s ∈ K' ∪ U_other, a s = (∏ s ∈ K', a s) * (∏ s ∈ U_other, a s) :=
      Finset.prod_union hK'_U_other_disj
    have h_prod_U_decomp : ∏ s ∈ U, a s = (∏ s ∈ U_w, a s) * (∏ s ∈ U_other, a s) := by
      rw [hU_decomp, Finset.prod_union hU_disj]
    -- The product over U_other has unit constant term
    have h_U_other_unit : IsUnit ((∏ s ∈ U_other, a s).coeff 0) :=
      isUnit_coeff_zero_prod_path (fun i _ => ha_inv i)
    -- Use coeff_eq_of_mul_eq_unit_path to cancel (∏ U_other)
    have h_coeff_eq : ∀ k ≤ n, ((∏ s ∈ K', a s) * (∏ s ∈ U_other, a s)).coeff k =
        ((∏ s ∈ U_w, a s) * (∏ s ∈ U_other, a s)).coeff k := by
      intro k hk
      calc ((∏ s ∈ K', a s) * (∏ s ∈ U_other, a s)).coeff k
        _ = (∏ s ∈ K' ∪ U_other, a s).coeff k := by rw [h_prod_K'_U_other]
        _ = (∏ s ∈ U, a s).coeff k := hU k hk (K' ∪ U_other) hK'_U_other_contains_U
        _ = ((∏ s ∈ U_w, a s) * (∏ s ∈ U_other, a s)).coeff k := by rw [h_prod_U_decomp]
    exact coeff_eq_of_mul_eq_unit_path h_U_other_unit h_coeff_eq m hm
  have h_tprod_approx : ∀ w : W, ∀ m ≤ n,
      (PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)).coeff m =
      (∏ s ∈ fiberFinset w, a s).coeff m := by
    intro w m hm; exact tprod_coeff_path (ha_fibers w) (h_fiber_determines w m hm)
  -- For w ∉ W_U, tprod_w is x^n-equivalent to 1
  have h_one : ∀ w ∉ W_U, ∀ m ≤ n,
      (PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)).coeff m =
      (1 : PowerSeries R).coeff m := by
    intro w hw m hm
    rw [h_tprod_approx w m hm, h_fiber_empty w hw]
  -- Use tprod_coeff_path to relate LHS to finite product
  rw [tprod_coeff_path ha (hU n (le_refl n))]
  -- Decompose the product over U into fiber products
  have h_decomp : ∏ s ∈ U, a s = ∏ w ∈ W_U, ∏ s ∈ U.filter (fun s => f s = w), a s := by
    rw [← Finset.prod_biUnion]
    · congr 1; ext s
      simp only [Finset.mem_biUnion, Finset.mem_filter, W_U]
      constructor
      · intro hs
        refine ⟨f s, ?_, hs, rfl⟩
        exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
      · intro ⟨_, _, hs, _⟩; exact hs
    · intro w1 _ w2 _ hne
      simp only [Function.onFun, Finset.disjoint_filter]
      intro s _ hs1 hs2; exact hne (hs1.symm.trans hs2)
  rw [h_decomp]
  -- W_U determines the outer coefficient
  have hW_U_det : DeterminesCoeffInProd
      (fun w : W => PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)) W_U n := by
    intro J hJ
    have hJ_split : J = W_U ∪ (J \ W_U) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hx; by_cases hxU : x ∈ W_U <;> [left; right] <;> [exact hxU; exact ⟨hx, hxU⟩]
      · intro hx; rcases hx with hx | ⟨hx, _⟩ <;> [exact hJ hx; exact hx]
    rw [hJ_split, Finset.prod_union (Finset.disjoint_sdiff)]
    have h_prod_one : ∀ m ≤ n, (∏ w ∈ J \ W_U,
        PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)).coeff m =
        (1 : PowerSeries R).coeff m := by
      intro m hm
      have aux : ∀ T : Finset W, T ⊆ J \ W_U → ∀ k ≤ n,
          (∏ w ∈ T, PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)).coeff k =
          (1 : PowerSeries R).coeff k := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => intro k _; simp
        | insert x s hxs hrec =>
          intro k hk
          rw [Finset.prod_insert hxs]
          have hx_in : x ∈ J \ W_U := hT (Finset.mem_insert_self x s)
          have hs_sub : s ⊆ J \ W_U := fun y hy => hT (Finset.mem_insert_of_mem hy)
          have hrec' := hrec hs_sub
          rw [coeff_mul_xn_equiv_one hrec' k hk]
          exact h_one x (Finset.mem_sdiff.mp hx_in).2 k hk
      exact aux (J \ W_U) (Finset.Subset.refl _) m hm
    exact coeff_mul_xn_equiv_one h_prod_one n (le_refl n)
  -- Use main
  rw [tprod_coeff_path ha_outer hW_U_det]
  -- Now show the finite products have the same n-th coefficient
  -- Key: for each w ∈ W_U, the factors agree on first n+1 coefficients
  have h_factors_agree : ∀ w ∈ W_U, ∀ m ≤ n,
      (∏ s ∈ U.filter (fun s => f s = w), a s).coeff m =
      (PowerSeries.tprod (fun s : {s : S // f s = w} => a s) (ha_fibers w)).coeff m := by
    intro w _ m hm
    rw [h_fiber_prod_eq w, h_tprod_approx w m hm]
  -- The n-th coefficient of a product depends only on the first n+1 coefficients of factors
  have h_prod_coeff_eq_gen : ∀ (T : Finset W) (g₁ g₂ : W → PowerSeries R),
      (∀ w ∈ T, ∀ m ≤ n, (g₁ w).coeff m = (g₂ w).coeff m) →
      ∀ k ≤ n, (∏ w ∈ T, g₁ w).coeff k = (∏ w ∈ T, g₂ w).coeff k := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro g₁ g₂ _ k _; simp
    | insert x s hxs hrec =>
      intro g₁ g₂ hg k hk
      rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
      have hx : ∀ m ≤ n, (g₁ x).coeff m = (g₂ x).coeff m := hg x (Finset.mem_insert_self x s)
      have hs : ∀ w ∈ s, ∀ m ≤ n, (g₁ w).coeff m = (g₂ w).coeff m :=
        fun w hw => hg w (Finset.mem_insert_of_mem hw)
      simp only [coeff_mul]
      apply Finset.sum_congr rfl
      intro ⟨i, j⟩ hij
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      have hi : i ≤ k := by omega
      have hj : j ≤ k := by omega
      rw [hx i (le_trans hi hk)]
      congr 1
      exact hrec g₁ g₂ hs j (le_trans hj hk)
  have h_prod_coeff_eq : ∀ (T : Finset W) (g₁ g₂ : W → PowerSeries R),
      (∀ w ∈ T, ∀ m ≤ n, (g₁ w).coeff m = (g₂ w).coeff m) →
      (∏ w ∈ T, g₁ w).coeff n = (∏ w ∈ T, g₂ w).coeff n := by
    intro T g₁ g₂ hg
    exact h_prod_coeff_eq_gen T g₁ g₂ hg n (le_refl n)
  exact h_prod_coeff_eq W_U _ _ h_factors_agree


/-- Congruence lemma for PowerSeries.tprod: equal families have equal products. -/
@[path]
private lemma tprod_congr_path {R : Type*} [CommRing R] {S : Type*} {a b : S → PowerSeries R} (hab : a = b)
    (ha : PowerSeries.Multipliable a) (hb : PowerSeries.Multipliable b) :
    PowerSeries.tprod a ha = PowerSeries.tprod b hb := by
  subst hab
  rfl

/-- The PowerSeries.tprod over a fiber of `Prod.fst` equals the PowerSeries.tprod over `J`. -/
@[path]
private lemma tprod_fiber_eq_tprod_path {R : Type*} [CommRing R] {I J : Type*} (a : I × J → PowerSeries R) (i : I)
    (ha_fiber : PowerSeries.Multipliable (fun s : {p : I × J // Prod.fst p = i} => a s.val))
    (ha_I_i : PowerSeries.Multipliable (fun j => a (i, j))) :
    PowerSeries.tprod (fun s : {p : I × J // Prod.fst p = i} => a s.val) ha_fiber =
    PowerSeries.tprod (fun j => a (i, j)) ha_I_i := by
  have h : (fun s : {p : I × J // Prod.fst p = i} => a s.val) =
           (fun j => a (i, j)) ∘ fiberEquiv I J i := by
    ext ⟨⟨i', j⟩, hp⟩
    simp only [Function.comp_apply, fiberEquiv] at hp ⊢
    congr 1
    ext; simp [hp]
  have hbij : Function.Bijective (fiberEquiv I J i) := (fiberEquiv I J i).bijective
  have hmult : PowerSeries.Multipliable ((fun j => a (i, j)) ∘ fiberEquiv I J i) := by
    rw [← h]
    exact ha_fiber
  calc PowerSeries.tprod (fun s : {p : I × J // Prod.fst p = i} => a s.val) ha_fiber
      = PowerSeries.tprod ((fun j => a (i, j)) ∘ fiberEquiv I J i) hmult := by
        apply tprod_congr_path h
    _ = PowerSeries.tprod (fun j => a (i, j)) ha_I_i := by
        exact tprod_reindex_path hbij ha_I_i

/-- Fubini rule: the iterated product over `I` then `J` is multipliable.
(Label: prop.fps.prods-mulable-rules.fubini1) -/
@[path]
private lemma multipliable_tprod_fubini_path {R : Type*} [CommRing R] {I J : Type*} {a : I × J → PowerSeries R}
    (ha : PowerSeries.Multipliable a)
    (ha_I : ∀ i : I, PowerSeries.Multipliable (fun j => a (i, j))) :
    PowerSeries.Multipliable (fun i : I => PowerSeries.tprod (fun j => a (i, j)) (ha_I i)) := by
  -- Define the projection f : I × J → I
  let f : I × J → I := Prod.fst
  -- For each i, the fiber {s : I × J // f s = i} is equivalent to J
  -- Define the bijection from fiber to J
  have he : ∀ i : I, Function.Bijective
      (fun (x : {s : I × J // f s = i}) => x.val.snd : {s : I × J // f s = i} → J) := by
    intro i
    constructor
    · intro ⟨⟨i1, j1⟩, h1⟩ ⟨⟨i2, j2⟩, h2⟩ heq
      simp only [f] at h1 h2
      subst h1 h2
      simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]
      exact heq
    · intro j
      exact ⟨⟨⟨i, j⟩, rfl⟩, rfl⟩
  -- For each i, the fiber family is multipliable
  have ha_fibers : ∀ i : I, PowerSeries.Multipliable (fun s : {s : I × J // f s = i} => a s) := by
    intro i
    let e : {s : I × J // f s = i} → J := fun x => x.val.snd
    have heq : (fun s : {s : I × J // f s = i} => a s) = (fun j => a (i, j)) ∘ e := by
      ext ⟨⟨i', j⟩, hi'⟩
      simp only [Function.comp_apply, e, f] at *
      subst hi'
      rfl
    rw [heq]
    exact multipliable_reindex_path (he i) (ha_I i)
  -- For each i, the PowerSeries.tprod over fiber equals PowerSeries.tprod over J
  have htprod_eq : ∀ i : I,
      PowerSeries.tprod (fun s : {s : I × J // f s = i} => a s) (ha_fibers i) =
      PowerSeries.tprod (fun j => a (i, j)) (ha_I i) := by
    intro i
    let e : {s : I × J // f s = i} → J := fun x => x.val.snd
    have heq : (fun s : {s : I × J // f s = i} => a s) = (fun j => a (i, j)) ∘ e := by
      ext ⟨⟨i', j⟩, hi'⟩
      simp only [Function.comp_apply, e, f] at *
      subst hi'
      rfl
    have h := tprod_reindex_path (he i) (ha_I i)
    have h2 : PowerSeries.tprod (fun s : {s : I × J // f s = i} => a s) (ha_fibers i) =
              PowerSeries.tprod ((fun j => a (i, j)) ∘ e) (multipliable_reindex_path (he i) (ha_I i)) := by
      congr 1
    rw [h2, h]
  -- Apply multipliable_prod_fibers_path and convert
  have h := multipliable_prod_fibers_path ha ha_fibers
  have hfam_eq : (fun i : I => PowerSeries.tprod (fun j => a (i, j)) (ha_I i)) =
      (fun i : I => PowerSeries.tprod (fun s : {s : I × J // f s = i} => a s) (ha_fibers i)) := by
    funext i
    exact (htprod_eq i).symm
  rw [hfam_eq]
  exact h

/-- Fubini rule: products over `I × J` can be computed as iterated products.
(Label: prop.fps.prods-mulable-rules.fubini1) -/
@[path]
private lemma tprod_fubini_path {R : Type*} [CommRing R] {I J : Type*} {a : I × J → PowerSeries R}
    (ha : PowerSeries.Multipliable a)
    (ha_I : ∀ i : I, PowerSeries.Multipliable (fun j => a (i, j)))
    (_ha_J : ∀ j : J, PowerSeries.Multipliable (fun i => a (i, j)))
    (ha_outer_I : PowerSeries.Multipliable (fun i : I => PowerSeries.tprod (fun j => a (i, j)) (ha_I i))
      := multipliable_tprod_fubini_path ha ha_I) :
    PowerSeries.tprod a ha = PowerSeries.tprod (fun i : I => PowerSeries.tprod (fun j => a (i, j)) (ha_I i)) ha_outer_I := by
  -- Step 1: Show that for each i, the fiber family is multipliable
  have ha_fibers : ∀ i : I, PowerSeries.Multipliable (fun s : {p : I × J // Prod.fst p = i} => a s.val) := by
    intro i
    have h : (fun s : {p : I × J // Prod.fst p = i} => a s.val) =
             (fun j => a (i, j)) ∘ fiberEquiv I J i := by
      ext ⟨⟨i', j⟩, hp⟩
      simp only [Function.comp_apply, fiberEquiv] at hp ⊢
      congr 1
      ext; simp [hp]
    rw [h]
    exact multipliable_reindex_path (fiberEquiv I J i).bijective (ha_I i)
  -- Step 2: Apply tprod_eq_tprod_fibers_path with f = Prod.fst
  have h1 := tprod_eq_tprod_fibers_path (f := Prod.fst) ha ha_fibers
  -- Step 3: Show that the outer family of fiber tprods equals the outer family of J tprods
  have h2 : (fun i : I => PowerSeries.tprod (fun s : {p : I × J // Prod.fst p = i} => a s.val) (ha_fibers i)) =
            (fun i : I => PowerSeries.tprod (fun j => a (i, j)) (ha_I i)) := by
    funext i
    exact tprod_fiber_eq_tprod_path a i (ha_fibers i) (ha_I i)
  -- Step 4: Use congruence to conclude
  rw [h1]
  apply tprod_congr_path h2

/-- The PowerSeries.tprod over a fiber of `Prod.snd` equals the PowerSeries.tprod over `I`. -/
@[path]
private lemma tprod_fiber_eq_tprod_snd_path {R : Type*} [CommRing R] {I J : Type*} (a : I × J → PowerSeries R) (j : J)
    (ha_fiber : PowerSeries.Multipliable (fun s : {p : I × J // Prod.snd p = j} => a s.val))
    (ha_J_j : PowerSeries.Multipliable (fun i => a (i, j))) :
    PowerSeries.tprod (fun s : {p : I × J // Prod.snd p = j} => a s.val) ha_fiber =
    PowerSeries.tprod (fun i => a (i, j)) ha_J_j := by
  have h : (fun s : {p : I × J // Prod.snd p = j} => a s.val) =
           (fun i => a (i, j)) ∘ fiberEquivSnd I J j := by
    ext ⟨⟨i, j'⟩, hp⟩
    simp only [Function.comp_apply, fiberEquivSnd]
    -- hp : j' = j, so (i, j') = (i, j)
    subst hp
    rfl
  have hbij : Function.Bijective (fiberEquivSnd I J j) := (fiberEquivSnd I J j).bijective
  have hmult : PowerSeries.Multipliable ((fun i => a (i, j)) ∘ fiberEquivSnd I J j) := by
    rw [← h]
    exact ha_fiber
  calc PowerSeries.tprod (fun s : {p : I × J // Prod.snd p = j} => a s.val) ha_fiber
      = PowerSeries.tprod ((fun i => a (i, j)) ∘ fiberEquivSnd I J j) hmult := by
        apply tprod_congr_path h
    _ = PowerSeries.tprod (fun i => a (i, j)) ha_J_j := by
        exact tprod_reindex_path hbij ha_J_j

/-- Fubini rule (J-first version): the iterated product over `J` then `I` is multipliable.
(Label: prop.fps.prods-mulable-rules.fubini1) -/
@[path]
private lemma multipliable_tprod_fubini_J_path {R : Type*} [CommRing R] {I J : Type*} {a : I × J → PowerSeries R}
    (ha : PowerSeries.Multipliable a)
    (ha_J : ∀ j : J, PowerSeries.Multipliable (fun i => a (i, j))) :
    PowerSeries.Multipliable (fun j : J => PowerSeries.tprod (fun i => a (i, j)) (ha_J j)) := by
  -- Define the projection f : I × J → J
  let f : I × J → J := Prod.snd
  -- For each j, the fiber {s : I × J // f s = j} is equivalent to I
  have he : ∀ j : J, Function.Bijective
      (fun (x : {s : I × J // f s = j}) => x.val.fst : {s : I × J // f s = j} → I) := by
    intro j
    constructor
    · intro ⟨⟨i1, j1⟩, h1⟩ ⟨⟨i2, j2⟩, h2⟩ heq
      simp only [f] at h1 h2
      subst h1 h2
      simp only [Subtype.mk.injEq, Prod.mk.injEq, and_true]
      exact heq
    · intro i
      exact ⟨⟨⟨i, j⟩, rfl⟩, rfl⟩
  -- For each j, the fiber family is multipliable
  have ha_fibers : ∀ j : J, PowerSeries.Multipliable (fun s : {s : I × J // f s = j} => a s) := by
    intro j
    let e : {s : I × J // f s = j} → I := fun x => x.val.fst
    have heq : (fun s : {s : I × J // f s = j} => a s) = (fun i => a (i, j)) ∘ e := by
      ext ⟨⟨i, j'⟩, hj'⟩
      simp only [Function.comp_apply, e, f] at *
      subst hj'
      rfl
    rw [heq]
    exact multipliable_reindex_path (he j) (ha_J j)
  -- For each j, the PowerSeries.tprod over fiber equals PowerSeries.tprod over I
  have htprod_eq : ∀ j : J,
      PowerSeries.tprod (fun s : {s : I × J // f s = j} => a s) (ha_fibers j) =
      PowerSeries.tprod (fun i => a (i, j)) (ha_J j) := by
    intro j
    let e : {s : I × J // f s = j} → I := fun x => x.val.fst
    have heq : (fun s : {s : I × J // f s = j} => a s) = (fun i => a (i, j)) ∘ e := by
      ext ⟨⟨i, j'⟩, hj'⟩
      simp only [Function.comp_apply, e, f] at *
      subst hj'
      rfl
    have h := tprod_reindex_path (he j) (ha_J j)
    have h2 : PowerSeries.tprod (fun s : {s : I × J // f s = j} => a s) (ha_fibers j) =
              PowerSeries.tprod ((fun i => a (i, j)) ∘ e) (multipliable_reindex_path (he j) (ha_J j)) := by
      congr 1
    rw [h2, h]
  -- Apply multipliable_prod_fibers_path and convert
  have h := multipliable_prod_fibers_path ha ha_fibers
  have hfam_eq : (fun j : J => PowerSeries.tprod (fun i => a (i, j)) (ha_J j)) =
      (fun j : J => PowerSeries.tprod (fun s : {s : I × J // f s = j} => a s) (ha_fibers j)) := by
    funext j
    exact (htprod_eq j).symm
  rw [hfam_eq]
  exact h

/-- Fubini rule (J-first version): products over `I × J` can be computed as iterated products
over `J` then `I`.
(Label: prop.fps.prods-mulable-rules.fubini1) -/
@[path]
private lemma tprod_fubini_J_path {R : Type*} [CommRing R] {I J : Type*} {a : I × J → PowerSeries R}
    (ha : PowerSeries.Multipliable a)
    (ha_J : ∀ j : J, PowerSeries.Multipliable (fun i => a (i, j)))
    (ha_outer_J : PowerSeries.Multipliable (fun j : J => PowerSeries.tprod (fun i => a (i, j)) (ha_J j))
      := multipliable_tprod_fubini_J_path ha ha_J) :
    PowerSeries.tprod a ha = PowerSeries.tprod (fun j : J => PowerSeries.tprod (fun i => a (i, j)) (ha_J j)) ha_outer_J := by
  -- Step 1: Show that for each j, the fiber family is multipliable
  have ha_fibers : ∀ j : J, PowerSeries.Multipliable (fun s : {p : I × J // Prod.snd p = j} => a s.val) := by
    intro j
    have h : (fun s : {p : I × J // Prod.snd p = j} => a s.val) =
             (fun i => a (i, j)) ∘ fiberEquivSnd I J j := by
      ext ⟨⟨i, j'⟩, hp⟩
      simp only [Function.comp_apply, fiberEquivSnd]
      subst hp
      rfl
    rw [h]
    exact multipliable_reindex_path (fiberEquivSnd I J j).bijective (ha_J j)
  -- Step 2: Apply tprod_eq_tprod_fibers_path with f = Prod.snd
  have h1 := tprod_eq_tprod_fibers_path (f := Prod.snd) ha ha_fibers
  -- Step 3: Show that the outer family of fiber tprods equals the outer family of I tprods
  have h2 : (fun j : J => PowerSeries.tprod (fun s : {p : I × J // Prod.snd p = j} => a s.val) (ha_fibers j)) =
            (fun j : J => PowerSeries.tprod (fun i => a (i, j)) (ha_J j)) := by
    funext j
    exact tprod_fiber_eq_tprod_snd_path a j (ha_fibers j) (ha_J j)
  -- Step 4: Use congruence to conclude
  rw [h1]
  apply tprod_congr_path h2

/-- Full Fubini rule: products over `I × J` can be computed as iterated products in either order.

This combines both directions of the Fubini rule:
- `∏_{(i,j) ∈ I × J} a_{(i,j)} = ∏_{i ∈ I} ∏_{j ∈ J} a_{(i,j)}`
- `∏_{(i,j) ∈ I × J} a_{(i,j)} = ∏_{j ∈ J} ∏_{i ∈ I} a_{(i,j)}`

(Label: prop.fps.prods-mulable-rules.fubini1) -/
@[path]
private lemma tprod_fubini_full_path {R : Type*} [CommRing R] {I J : Type*} {a : I × J → PowerSeries R}
    (ha : PowerSeries.Multipliable a)
    (ha_I : ∀ i : I, PowerSeries.Multipliable (fun j => a (i, j)))
    (ha_J : ∀ j : J, PowerSeries.Multipliable (fun i => a (i, j)))
    (ha_outer_I : PowerSeries.Multipliable (fun i : I => PowerSeries.tprod (fun j => a (i, j)) (ha_I i))
      := multipliable_tprod_fubini_path ha ha_I)
    (ha_outer_J : PowerSeries.Multipliable (fun j : J => PowerSeries.tprod (fun i => a (i, j)) (ha_J j))
      := multipliable_tprod_fubini_J_path ha ha_J) :
    PowerSeries.tprod (fun i : I => PowerSeries.tprod (fun j => a (i, j)) (ha_I i)) ha_outer_I =
    PowerSeries.tprod a ha ∧
    PowerSeries.tprod a ha =
    PowerSeries.tprod (fun j : J => PowerSeries.tprod (fun i => a (i, j)) (ha_J j)) ha_outer_J := by
  constructor
  · exact (tprod_fubini_path ha ha_I ha_J).symm
  · exact tprod_fubini_J_path ha ha_J

/-- Fubini rule for invertible FPS: no additional multipliability assumptions needed.
(Label: prop.fps.prods-mulable-rules.fubini) -/
@[path]
private lemma fubini_prod_invertible_path {R : Type*} [CommRing R] {I J : Type*} {a : I × J → PowerSeries R}
    (ha : PowerSeries.Multipliable a)
    (ha_inv : ∀ p, IsUnit ((a p).coeff 0)) :
    (∀ i : I, PowerSeries.Multipliable (fun j => a (i, j))) ∧
    (∀ j : J, PowerSeries.Multipliable (fun i => a (i, j))) := by
  constructor
  · intro i
    have h : PowerSeries.Multipliable (fun p : {p : I × J // p.1 = i} => a p) :=
      multipliable_subfamily_path ha ha_inv {p : I × J | p.1 = i}
    let f : J → {p : I × J // p.1 = i} := fun j => ⟨(i, j), rfl⟩
    have hf : Function.Bijective f := ⟨
      fun j1 j2 hj => congrArg (fun x => x.val.2) hj,
      fun ⟨⟨i', j⟩, hi'⟩ => ⟨j, by ext; exact hi'.symm; rfl⟩⟩
    convert multipliable_reindex_path hf h using 1
    funext j
    rfl
  · intro j
    have h : PowerSeries.Multipliable (fun p : {p : I × J // p.2 = j} => a p) :=
      multipliable_subfamily_path ha ha_inv {p : I × J | p.2 = j}
    let f : I → {p : I × J // p.2 = j} := fun i => ⟨(i, j), rfl⟩
    have hf : Function.Bijective f := ⟨
      fun i1 i2 hi => congrArg (fun x => x.val.1) hi,
      fun ⟨⟨i, j'⟩, hj'⟩ => ⟨i, by ext; rfl; exact hj'.symm⟩⟩
    convert multipliable_reindex_path hf h using 1
    funext i
    rfl


/-- If `M` is an `x^n`-approximator, then any finite superset `J` gives the same
first `n+1` coefficients.
(Label: prop.fps.infprod-approx-xneq part (a)) -/
@[path]
private lemma xn_approximator_superset_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {M : Finset I} {n : ℕ}
    (hM : IsXnApproximator a M n) {J : Finset I} (hMJ : M ⊆ J) (m : ℕ) (hm : m ≤ n) :
    (∏ i ∈ J, a i).coeff m = (∏ i ∈ M, a i).coeff m := by
  exact hM m hm J hMJ

/-- For a multipliable family, the infinite product's coefficients match those of any approximator.
(Label: prop.fps.infprod-approx-xneq part (b)) -/
@[path]
private lemma tprod_coeff_eq_approximator_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R}
    (ha : PowerSeries.Multipliable a) {M : Finset I} {n : ℕ}
    (hM : IsXnApproximator a M n) (m : ℕ) (hm : m ≤ n) :
    (PowerSeries.tprod a ha).coeff m = (∏ i ∈ M, a i).coeff m :=
  tprod_coeff_path ha (hM m hm)


/-- If `M` is an `x^n`-approximator, then any finite superset `J` gives an x^n-equivalent
finite product.
(Label: prop.fps.infprod-approx-xneq part (a))

This is the x^n-equivalence form of the approximator property: for any finite
`J ⊇ M`, we have `∏_{i∈J} a_i ≡[x^n] ∏_{i∈M} a_i`. -/
@[path]
private lemma xn_approximator_superset_xnEquiv_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R} {M : Finset I} {n : ℕ}
    (hM : IsXnApproximator a M n) {J : Finset I} (hMJ : M ⊆ J) :
    (∏ i ∈ J, a i) ≡[x^n] (∏ i ∈ M, a i) := fun m hm =>
  xn_approximator_superset_path hM hMJ m hm

/-- For a multipliable family, the infinite product is x^n-equivalent to the product
over any x^n-approximator.
(Label: prop.fps.infprod-approx-xneq part (b))

This is the x^n-equivalence form: if `M` is an x^n-approximator for a multipliable
family `(a_i)_{i∈I}`, then `∏_{i∈I} a_i ≡[x^n] ∏_{i∈M} a_i`. -/
@[path]
private lemma tprod_xnEquiv_approximator_path {R : Type*} [CommRing R] {I : Type*} {a : I → PowerSeries R}
    (ha : PowerSeries.Multipliable a) {M : Finset I} {n : ℕ}
    (hM : IsXnApproximator a M n) :
    (PowerSeries.tprod a ha) ≡[x^n] (∏ i ∈ M, a i) := fun m hm =>
  tprod_coeff_eq_approximator_path ha hM m hm




/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_prod_one_add_pow_two_eq_path
  [CommRing R]
-- given
  (m : ℕ) :
-- imply
  ∏ i ∈ Finset.range (m + 1), (1 + (X : PowerSeries R) ^ 2 ^ i) = (1 - X ^ 2 ^ (m + 1)) * invOfUnit (1 - X) 1 := by
-- proof
  apply prod_one_add_pow_two_eq_path m

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_determinesCoeffInProd_mono_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M₁ M₂ : Finset I}
  {n : ℕ}
-- given
  (h : DeterminesCoeffInProd a M₁ n)
  (hsub : M₁ ⊆ M₂) :
-- imply
  DeterminesCoeffInProd a M₂ n := by
-- proof
  apply determinesCoeffInProd_mono_path h hsub

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_determinesCoeffInSum_mono_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M₁ M₂ : Finset I}
  {n : ℕ}
-- given
  (h : DeterminesCoeffInSum a M₁ n)
  (hsub : M₁ ⊆ M₂) :
-- imply
  DeterminesCoeffInSum a M₂ n := by
-- proof
  apply determinesCoeffInSum_mono_path h hsub

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_coeffFinitelyDeterminedInProd_of_finite_path
  [CommRing R]
  [Fintype I]
-- given
  (a : I → PowerSeries R)
  (n : ℕ) :
-- imply
  CoeffFinitelyDeterminedInProd a n := by
-- proof
  apply coeffFinitelyDeterminedInProd_of_finite_path a n

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_coeffFinitelyDeterminedInSum_of_finite_path
  [CommRing R]
  [Fintype I]
-- given
  (a : I → PowerSeries R)
  (n : ℕ) :
-- imply
  CoeffFinitelyDeterminedInSum a n := by
-- proof
  apply coeffFinitelyDeterminedInSum_of_finite_path a n

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_determinesCoeffInSum_empty_iff_path
  [CommRing R]
-- given
  (a : I → PowerSeries R)
  (n : ℕ) :
-- imply
  DeterminesCoeffInSum a ∅ n ↔ ∀ i : I, (a i).coeff n = 0 := by
-- proof
  apply determinesCoeffInSum_empty_iff_path a n

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_determinesCoeffInProd_empty_iff_path
  [CommRing R]
-- given
  (a : I → PowerSeries R)
  (n : ℕ) :
-- imply
  DeterminesCoeffInProd a ∅ n ↔ ∀ J : Finset I, (∏ i ∈ J, a i).coeff n = (1 : PowerSeries R).coeff n := by
-- proof
  apply determinesCoeffInProd_empty_iff_path a n

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_coeffFinitelyDeterminedInSum_value_unique_path
  [CommRing R]
  {a : I → PowerSeries R}
  {n : ℕ}
  {M₁ M₂ : Finset I}
-- given
  (hM₁ : DeterminesCoeffInSum a M₁ n)
  (hM₂ : DeterminesCoeffInSum a M₂ n) :
-- imply
  (∑ i ∈ M₁, a i).coeff n = (∑ i ∈ M₂, a i).coeff n := by
-- proof
  apply coeffFinitelyDeterminedInSum_value_unique_path hM₁ hM₂

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_coeffFinitelyDeterminedInProd_value_unique_path
  [CommRing R]
  {a : I → PowerSeries R}
  {n : ℕ}
  {M₁ M₂ : Finset I}
-- given
  (hM₁ : DeterminesCoeffInProd a M₁ n)
  (hM₂ : DeterminesCoeffInProd a M₂ n) :
-- imply
  (∏ i ∈ M₁, a i).coeff n = (∏ i ∈ M₂, a i).coeff n := by
-- proof
  apply coeffFinitelyDeterminedInProd_value_unique_path hM₁ hM₂

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_coeffFinitelyDeterminedInSum_of_finite_support_path
  [CommRing R]
-- given
  (a : I → PowerSeries R)
  (n : ℕ)
  (h : {i : I | (a i).coeff n ≠ 0}.Finite) :
-- imply
  CoeffFinitelyDeterminedInSum a n := by
-- proof
  apply coeffFinitelyDeterminedInSum_of_finite_support_path a n h

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_summable_iff_coeff_finitely_determined_path
  [CommRing R]
-- given
  (a : I → PowerSeries R) :
-- imply
  (∀ n : ℕ, {i : I | (a i).coeff n ≠ 0}.Finite) ↔ (∀ n : ℕ, CoeffFinitelyDeterminedInSum a n) := by
-- proof
  apply summable_iff_coeff_finitely_determined_path a

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_coeff_eq_of_determines_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M₁ M₂ : Finset I}
  {n : ℕ}
-- given
  (h₀ : DeterminesCoeffInProd a M₁ n)
  (h₁ : DeterminesCoeffInProd a M₂ n) :
-- imply
  (∏ i ∈ M₁, a i).coeff n = (∏ i ∈ M₂, a i).coeff n := by
-- proof
  apply main h₀ h₁

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_coeff_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M : Finset I}
  {n : ℕ}
-- given
  (ha : PowerSeries.Multipliable a)
  (hM : DeterminesCoeffInProd a M n) :
-- imply
  (tprod a ha).coeff n = (∏ i ∈ M, a i).coeff n := by
-- proof
  apply tprod_coeff_path ha hM

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_eq_finprod_path
  [CommRing R]
  [Fintype I]
-- given
  (a : I → PowerSeries R)
  (ha : PowerSeries.Multipliable a) :
-- imply
  tprod a ha = ∏ i : I, a i := by
-- proof
  apply tprod_eq_finprod_path a ha

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_isXnApproximator_mono_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M : Finset I}
  {n m : ℕ}
-- given
  (hM : IsXnApproximator a M n)
  (hmn : m ≤ n) :
-- imply
  IsXnApproximator a M m := by
-- proof
  apply isXnApproximator_mono_path hM hmn

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_isXnApproximator_superset_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M N : Finset I}
  {n : ℕ}
-- given
  (hM : IsXnApproximator a M n)
  (hMN : M ⊆ N) :
-- imply
  IsXnApproximator a N n := by
-- proof
  apply isXnApproximator_superset_path hM hMN

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_isXnApproximator_empty_of_forall_eq_one_path
  [CommRing R]
  {a : I → PowerSeries R}
-- given
  (ha : ∀ i, a i = 1)
  (n : ℕ) :
-- imply
  IsXnApproximator a ∅ n := by
-- proof
  apply isXnApproximator_empty_of_forall_eq_one_path ha n

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_isXnApproximator_determines_coeff_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M : Finset I}
  {n : ℕ}
-- given
  (hM : IsXnApproximator a M n) :
-- imply
  DeterminesCoeffInProd a M n := by
-- proof
  apply isXnApproximator_determines_coeff_path hM

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_exists_xn_approximator_path
  [CommRing R]
  [DecidableEq I]
-- given
  (a : I → PowerSeries R)
  (ha : PowerSeries.Multipliable a)
  (n : ℕ) :
-- imply
  ∃ M : Finset I, IsXnApproximator a M n := by
-- proof
  apply exists_xn_approximator_path a ha n

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_coeff_mul_one_add_eq_of_coeff_zero_path
  [CommRing R]
  {a f : PowerSeries R}
  {n : ℕ}
-- given
  (m : ℕ)
  (hf : ∀ m ≤ n, f.coeff m = 0)
  (hm : m ≤ n) :
-- imply
  (a * (1 + f)).coeff m = a.coeff m := by
-- proof
  apply coeff_mul_one_add_eq_of_coeff_zero_path hf m hm

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_coeff_mul_prod_one_add_eq_path
  [CommRing R]
  {a : PowerSeries R}
  {J : Finset I}
  {f : I → PowerSeries R}
  {n : ℕ}
-- given
  (m : ℕ)
  (hf : ∀ i ∈ J, ∀ m ≤ n, (f i).coeff m = 0)
  (hm : m ≤ n) :
-- imply
  (a * ∏ i ∈ J, (1 + f i)).coeff m = a.coeff m := by
-- proof
  apply coeff_mul_prod_one_add_eq_path hf m hm

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_one_add_of_summable_path
  [CommRing R]
  {f : I → PowerSeries R}
-- given
  (hf : ∀ n : ℕ, {i : I | (f i).coeff n ≠ 0}.Finite) :
-- imply
  PowerSeries.Multipliable (fun i => 1 + f i) := by
-- proof
  apply multipliable_one_add_of_summable_path hf

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_of_finite_ne_one_path
  [CommRing R]
-- given
  (a : I → PowerSeries R)
  (h : {i : I | a i ≠ 1}.Finite) :
-- imply
  PowerSeries.Multipliable a := by
-- proof
  apply multipliable_of_finite_ne_one_path a h

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_const_one_path
  [CommRing R] :
-- imply
  PowerSeries.Multipliable (fun _ : I => (1 : PowerSeries R)) := by
-- proof
  apply multipliable_const_one_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_const_one_path
  [CommRing R]
-- given
  (h : PowerSeries.Multipliable (fun _ : I => (1 : PowerSeries R)) := multipliable_const_one_path) :
-- imply
  tprod (fun _ : I => (1 : PowerSeries R)) h = 1 := by
-- proof
  apply tprod_const_one_path h

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_empty_path
  [CommRing R]
-- given
  (a : Empty → PowerSeries R) :
-- imply
  PowerSeries.Multipliable a := by
-- proof
  apply multipliable_empty_path a

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_empty_path
  [CommRing R]
-- given
  (a : Empty → PowerSeries R)
  (h : PowerSeries.Multipliable a := multipliable_empty_path a) :
-- imply
  tprod a h = 1 := by
-- proof
  apply tprod_empty_path a h

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_singleton_path
  [CommRing R]
  [Unique I]
-- given
  (a : I → PowerSeries R) :
-- imply
  PowerSeries.Multipliable a := by
-- proof
  apply multipliable_singleton_path a

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_singleton_path
  [CommRing R]
  [Unique I]
-- given
  (a : I → PowerSeries R)
  (h : PowerSeries.Multipliable a := multipliable_singleton_path a) :
-- imply
  tprod a h = a default := by
-- proof
  apply tprod_singleton_path a h

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_of_zero_mem_path
  [CommRing R]
  {j : I}
-- given
  (a : I → PowerSeries R)
  (hj : a j = 0) :
-- imply
  PowerSeries.Multipliable a := by
-- proof
  apply multipliable_of_zero_mem_path a hj

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_one_add_pow_two_path
  [CommRing R] :
-- imply
  PowerSeries.Multipliable (fun i : ℕ => (1 : PowerSeries R) + X ^ 2 ^ i) := by
-- proof
  apply multipliable_one_add_pow_two_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_one_add_pow_two_eq_path
  [CommRing R] :
-- imply
  tprod (fun i : ℕ => (1 : PowerSeries R) + X ^ 2 ^ i) multipliable_one_add_pow_two_path = invOfUnit (1 - X) 1 := by
-- proof
  apply tprod_one_add_pow_two_eq_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_of_union_path
  [CommRing R]
  {a : I → PowerSeries R}
  {J : Set I}
-- given
  (hJ : PowerSeries.Multipliable (fun i : J => a i))
  (hIJ : PowerSeries.Multipliable (fun i : ↑(Set.univ \ J) => a i)) :
-- imply
  PowerSeries.Multipliable a := by
-- proof
  apply multipliable_of_union_path hJ hIJ

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_eq_tprod_mul_tprod_path
  [CommRing R]
  {a : I → PowerSeries R}
  {J : Set I}
-- given
  (ha : PowerSeries.Multipliable a)
  (hJ : PowerSeries.Multipliable (fun i : J => a i))
  (hIJ : PowerSeries.Multipliable (fun i : ↑(Set.univ \ J) => a i)) :
-- imply
  tprod a ha = tprod (fun i : J => a i) hJ * tprod (fun i : ↑(Set.univ \ J) => a i) hIJ := by
-- proof
  apply tprod_eq_tprod_mul_tprod_path ha hJ hIJ

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_mul_path
  [CommRing R]
  {a b : I → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (hb : PowerSeries.Multipliable b) :
-- imply
  PowerSeries.Multipliable (fun i => a i * b i) := by
-- proof
  apply multipliable_mul_path ha hb

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_mul_eq_mul_tprod_path
  [CommRing R]
  {a b : I → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (hb : PowerSeries.Multipliable b)
  (hab : PowerSeries.Multipliable (fun i => a i * b i) := multipliable_mul_path ha hb) :
-- imply
  tprod (fun i => a i * b i) hab = tprod a ha * tprod b hb := by
-- proof
  apply tprod_mul_eq_mul_tprod_path ha hb hab

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_div_path
  [CommRing R]
  {a b : I → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (hb : PowerSeries.Multipliable b)
  (hb_inv : ∀ i, IsUnit ((b i).coeff 0)) :
-- imply
  PowerSeries.Multipliable (fun i => a i * Ring.inverse (b i)) := by
-- proof
  apply multipliable_div_path ha hb hb_inv

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_div_eq_div_tprod_path
  [CommRing R]
  {a b : I → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (hb : PowerSeries.Multipliable b)
  (hb_inv : ∀ i, IsUnit ((b i).coeff 0))
  (hab : PowerSeries.Multipliable (fun i => a i * Ring.inverse (b i)) := multipliable_div_path ha hb hb_inv) :
-- imply
  tprod (fun i => a i * Ring.inverse (b i)) hab = tprod a ha * Ring.inverse (tprod b hb) := by
-- proof
  apply tprod_div_eq_div_tprod_path ha hb hb_inv hab

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_isXnApproximator_inter_subfamily_path
  [CommRing R]
  {a : I → PowerSeries R}
  {U : Finset I}
  {n : ℕ}
-- given
  (hU : IsXnApproximator a U n)
  (ha_inv : ∀ i, IsUnit ((a i).coeff 0))
  (J : Set I) :
-- imply
  IsXnApproximator (fun i : J => a i) (U.preimage Subtype.val Subtype.val_injective.injOn) n := by
-- proof
  apply isXnApproximator_inter_subfamily_path hU ha_inv J

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_subfamily_path
  [CommRing R]
  {a : I → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (ha_inv : ∀ i, IsUnit ((a i).coeff 0))
  (J : Set I) :
-- imply
  PowerSeries.Multipliable (fun i : J => a i) := by
-- proof
  apply multipliable_subfamily_path ha ha_inv J

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_reindex_path
  [CommRing R]
  {f : S → T}
  {a : T → PowerSeries R}
-- given
  (hf : Function.Bijective f)
  (ha : PowerSeries.Multipliable a) :
-- imply
  PowerSeries.Multipliable (a ∘ f) := by
-- proof
  apply multipliable_reindex_path hf ha

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_reindex_path
  [CommRing R]
  {f : S → T}
  {a : T → PowerSeries R}
-- given
  (hf : Function.Bijective f)
  (ha : PowerSeries.Multipliable a)
  (haf : PowerSeries.Multipliable (a ∘ f) := multipliable_reindex_path hf ha) :
-- imply
  tprod (a ∘ f) haf = tprod a ha := by
-- proof
  apply tprod_reindex_path hf ha haf

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_prod_fibers_path
  [CommRing R]
  {f : S → W}
  {a : S → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (ha_fibers : ∀ w : W, PowerSeries.Multipliable (fun s : Subtype (fun (s : S) => f s = w) => a s)) :
-- imply
  PowerSeries.Multipliable (fun w : W => tprod (fun s : Subtype (fun (s : S) => f s = w) => a s) (ha_fibers w)) := by
-- proof
  apply multipliable_prod_fibers_path ha ha_fibers

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_prod_fibers_inv_path
  [CommRing R]
  {f : S → W}
  {a : S → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (ha_inv : ∀ s, IsUnit ((a s).coeff 0))
  (ha_fibers : ∀ w : W, PowerSeries.Multipliable (fun s : Subtype (fun (s : S) => f s = w) => a s) := fun w => multipliable_subfamily_path ha ha_inv {s | f s = w}) :
-- imply
  PowerSeries.Multipliable (fun w : W => tprod (fun s : Subtype (fun (s : S) => f s = w) => a s) (ha_fibers w)) := by
-- proof
  apply multipliable_prod_fibers_inv_path ha ha_inv ha_fibers

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_eq_tprod_fibers_path
  [CommRing R]
  {f : S → W}
  {a : S → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (ha_fibers : ∀ w : W, PowerSeries.Multipliable (fun s : Subtype (fun (s : S) => f s = w) => a s))
  (ha_outer : PowerSeries.Multipliable (fun w : W => tprod (fun s : Subtype (fun (s : S) => f s = w) => a s) (ha_fibers w)) := multipliable_prod_fibers_path ha ha_fibers) :
-- imply
  tprod a ha = tprod (fun w : W => tprod (fun s : Subtype (fun (s : S) => f s = w) => a s) (ha_fibers w)) ha_outer := by
-- proof
  apply tprod_eq_tprod_fibers_path ha ha_fibers ha_outer

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_eq_tprod_fibers_inv_path
  [CommRing R]
  {f : S → W}
  {a : S → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (ha_inv : ∀ s, IsUnit ((a s).coeff 0))
  (ha_fibers : ∀ w : W, PowerSeries.Multipliable (fun s : Subtype (fun (s : S) => f s = w) => a s) := fun w => multipliable_subfamily_path ha ha_inv {s | f s = w})
  (ha_outer : PowerSeries.Multipliable (fun w : W => tprod (fun s : Subtype (fun (s : S) => f s = w) => a s) (ha_fibers w)) := multipliable_prod_fibers_inv_path ha ha_inv ha_fibers) :
-- imply
  tprod a ha = tprod (fun w : W => tprod (fun s : Subtype (fun (s : S) => f s = w) => a s) (ha_fibers w)) ha_outer := by
-- proof
  apply tprod_eq_tprod_fibers_inv_path ha ha_inv ha_fibers ha_outer

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_tprod_fubini_path
  [CommRing R]
  {a : I × J → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (ha_I : ∀ i : I, PowerSeries.Multipliable (fun j => a (i, j))) :
-- imply
  PowerSeries.Multipliable (fun i : I => tprod (fun j => a (i, j)) (ha_I i)) := by
-- proof
  apply multipliable_tprod_fubini_path ha ha_I

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_fubini_path
  [CommRing R]
  {a : I × J → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (ha_I : ∀ i : I, PowerSeries.Multipliable (fun j => a (i, j)))
  (ha_J : ∀ j : J, PowerSeries.Multipliable (fun i => a (i, j)))
  (ha_outer_I : PowerSeries.Multipliable (fun i : I => tprod (fun j => a (i, j)) (ha_I i)) := multipliable_tprod_fubini_path ha ha_I) :
-- imply
  tprod a ha = tprod (fun i : I => tprod (fun j => a (i, j)) (ha_I i)) ha_outer_I := by
-- proof
  apply tprod_fubini_path ha ha_I ha_J ha_outer_I

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_multipliable_tprod_fubini_J_path
  [CommRing R]
  {a : I × J → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (ha_J : ∀ j : J, PowerSeries.Multipliable (fun i => a (i, j))) :
-- imply
  PowerSeries.Multipliable (fun j : J => tprod (fun i => a (i, j)) (ha_J j)) := by
-- proof
  apply multipliable_tprod_fubini_J_path ha ha_J

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_fubini_J_path
  [CommRing R]
  {a : I × J → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (ha_J : ∀ j : J, PowerSeries.Multipliable (fun i => a (i, j)))
  (ha_outer_J : PowerSeries.Multipliable (fun j : J => tprod (fun i => a (i, j)) (ha_J j)) := multipliable_tprod_fubini_J_path ha ha_J) :
-- imply
  tprod a ha = tprod (fun j : J => tprod (fun i => a (i, j)) (ha_J j)) ha_outer_J := by
-- proof
  apply tprod_fubini_J_path ha ha_J ha_outer_J

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_fubini_full_path
  [CommRing R]
  {a : I × J → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (ha_I : ∀ i : I, PowerSeries.Multipliable (fun j => a (i, j)))
  (ha_J : ∀ j : J, PowerSeries.Multipliable (fun i => a (i, j)))
  (ha_outer_I : PowerSeries.Multipliable (fun i : I => tprod (fun j => a (i, j)) (ha_I i)) := multipliable_tprod_fubini_path ha ha_I)
  (ha_outer_J : PowerSeries.Multipliable (fun j : J => tprod (fun i => a (i, j)) (ha_J j)) := multipliable_tprod_fubini_J_path ha ha_J) :
-- imply
  tprod (fun i : I => tprod (fun j => a (i, j)) (ha_I i)) ha_outer_I = tprod a ha ∧ tprod a ha = tprod (fun j : J => tprod (fun i => a (i, j)) (ha_J j)) ha_outer_J := by
-- proof
  apply tprod_fubini_full_path ha ha_I ha_J ha_outer_I ha_outer_J

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_fubini_prod_invertible_path
  [CommRing R]
  {a : I × J → PowerSeries R}
-- given
  (ha : PowerSeries.Multipliable a)
  (ha_inv : ∀ p, IsUnit ((a p).coeff 0)) :
-- imply
  (∀ i : I, PowerSeries.Multipliable (fun j => a (i, j))) ∧ (∀ j : J, PowerSeries.Multipliable (fun i => a (i, j))) := by
-- proof
  apply fubini_prod_invertible_path ha ha_inv

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_xn_approximator_superset_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M : Finset I}
  {n : ℕ}
  {J : Finset I}
-- given
  (m : ℕ)
  (hM : IsXnApproximator a M n)
  (hMJ : M ⊆ J)
  (hm : m ≤ n) :
-- imply
  (∏ i ∈ J, a i).coeff m = (∏ i ∈ M, a i).coeff m := by
-- proof
  apply xn_approximator_superset_path hM hMJ m hm

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_coeff_eq_approximator_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M : Finset I}
  {n : ℕ}
-- given
  (m : ℕ)
  (ha : PowerSeries.Multipliable a)
  (hM : IsXnApproximator a M n)
  (hm : m ≤ n) :
-- imply
  (tprod a ha).coeff m = (∏ i ∈ M, a i).coeff m := by
-- proof
  apply tprod_coeff_eq_approximator_path ha hM m hm

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_xn_approximator_superset_xnEquiv_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M : Finset I}
  {n : ℕ}
  {J : Finset I}
-- given
  (hM : IsXnApproximator a M n)
  (hMJ : M ⊆ J) :
-- imply
  XnEquiv n (∏ i ∈ J, a i) (∏ i ∈ M, a i) := by
-- proof
  apply xn_approximator_superset_xnEquiv_path hM hMJ

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma ip_tprod_xnEquiv_approximator_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M : Finset I}
  {n : ℕ}
-- given
  (ha : PowerSeries.Multipliable a)
  (hM : IsXnApproximator a M n) :
-- imply
  XnEquiv n (tprod a ha) (∏ i ∈ M, a i) := by
-- proof
  apply tprod_xnEquiv_approximator_path ha hM

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_one_sub_mul_one_add_path
  [CommRing R]
-- given
  (a : PowerSeries R) :
-- imply
  (1 - a) * (1 + a) = 1 - a^2 := by
-- proof
  apply one_sub_mul_one_add_path a

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_one_sub_X_mul_prod_eq_path
  [CommRing R]
-- given
  (m : ℕ) :
-- imply
  (1 - X) * ∏ i ∈ Finset.range (m + 1), (1 + (X : PowerSeries R) ^ 2 ^ i) = 1 - X ^ 2 ^ (m + 1) := by
-- proof
  apply one_sub_X_mul_prod_eq_path m

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_coeff_mul_one_add_X_pow'_path
  [CommRing R]
  [Nontrivial R]
  {f : R⟦X⟧}
  {k n : ℕ}
-- given
  (hk : n < k) :
-- imply
  (f * (1 + X ^ k)).coeff n = f.coeff n := by
-- proof
  apply coeff_mul_one_add_X_pow'_path hk

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_range_determines_coeff_one_add_pow_two'_path
  [CommRing R]
  [Nontrivial R]
-- given
  (n : ℕ) :
-- imply
  DeterminesCoeffInProd (fun i : ℕ => (1 : R⟦X⟧) + X ^ 2 ^ i) (Finset.range (n + 1)) n := by
-- proof
  apply range_determines_coeff_one_add_pow_two'_path n

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_coeff_one_sub_X_pow_mul'_path
  [CommRing R]
  [Nontrivial R]
  {f : R⟦X⟧}
  {k n : ℕ}
-- given
  (hk : n < k) :
-- imply
  ((1 - X ^ k) * f).coeff n = f.coeff n := by
-- proof
  apply coeff_one_sub_X_pow_mul'_path hk

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_finset_prod_inverse_path
  [CommRing R]
  [DecidableEq I]
  {M : Finset I}
  {b : I → PowerSeries R} :
-- imply
  Ring.inverse (∏ i ∈ M, b i) = ∏ i ∈ M, Ring.inverse (b i) := by
-- proof
  apply finset_prod_inverse_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_finset_prod_mul_inverse_path
  [CommRing R]
  [DecidableEq I]
  {M : Finset I}
  {a b : I → PowerSeries R} :
-- imply
  (∏ i ∈ M, a i * Ring.inverse (b i)) = (∏ i ∈ M, a i) * Ring.inverse (∏ i ∈ M, b i) := by
-- proof
  apply finset_prod_mul_inverse_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_coeff_invOfUnit_eq_of_coeff_eq_path
  [CommRing R]
  {φ ψ : R⟦X⟧}
  {u v : Rˣ}
-- given
  (n : ℕ)
  (huv : (u : R) = v)
  (hφψ : ∀ m ≤ n, φ.coeff m = ψ.coeff m) :
-- imply
  ∀ m ≤ n, (invOfUnit φ u).coeff m = (invOfUnit ψ v).coeff m := by
-- proof
  apply coeff_invOfUnit_eq_of_coeff_eq_path n huv hφψ

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_coeff_Ring_inverse_eq_of_coeff_eq_path
  [CommRing R]
  {φ ψ : R⟦X⟧}
-- given
  (n : ℕ)
  (hφ : IsUnit (constantCoeff φ))
  (hψ : IsUnit (constantCoeff ψ))
  (hφψ : ∀ m ≤ n, φ.coeff m = ψ.coeff m) :
-- imply
  ∀ m ≤ n, (Ring.inverse φ).coeff m = (Ring.inverse ψ).coeff m := by
-- proof
  apply coeff_Ring_inverse_eq_of_coeff_eq_path n hφ hψ hφψ

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_coeff_mul_eq_of_coeff_eq'_path
  [CommRing R]
  {φ₁ φ₂ ψ₁ ψ₂ : R⟦X⟧}
-- given
  (n : ℕ)
  (h₀ : ∀ m ≤ n, φ₁.coeff m = ψ₁.coeff m)
  (h₁ : ∀ m ≤ n, φ₂.coeff m = ψ₂.coeff m) :
-- imply
  ∀ m ≤ n, (φ₁ * φ₂).coeff m = (ψ₁ * ψ₂).coeff m := by
-- proof
  apply coeff_mul_eq_of_coeff_eq'_path n h₀ h₁

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_constantCoeff_prod_path
  [CommRing R]
  [DecidableEq I]
  {M : Finset I}
  {c : I → PowerSeries R} :
-- imply
  constantCoeff (∏ i ∈ M, c i) = ∏ i ∈ M, constantCoeff (c i) := by
-- proof
  apply constantCoeff_prod_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_isUnit_constantCoeff_prod_path
  [CommRing R]
  [DecidableEq I]
  {M : Finset I}
  {c : I → PowerSeries R}
-- given
  (h : ∀ i ∈ M, IsUnit (constantCoeff (c i))) :
-- imply
  IsUnit (constantCoeff (∏ i ∈ M, c i)) := by
-- proof
  apply isUnit_constantCoeff_prod_path h

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_isUnit_coeff_zero_prod_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M : Finset I}
-- given
  (h : ∀ i ∈ M, IsUnit ((a i).coeff 0)) :
-- imply
  IsUnit ((∏ i ∈ M, a i).coeff 0) := by
-- proof
  apply isUnit_coeff_zero_prod_path h

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_isUnit_prod_of_forall_isUnit_coeff_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M : Finset I}
-- given
  (h : ∀ i ∈ M, IsUnit ((a i).coeff 0)) :
-- imply
  IsUnit (∏ i ∈ M, a i) := by
-- proof
  apply isUnit_prod_of_forall_isUnit_coeff_path h

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_superset'_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M N : Finset I}
  {n : ℕ}
-- given
  (hM : DeterminesCoeffInProd a M n)
  (hMN : M ⊆ N) :
-- imply
  DeterminesCoeffInProd a N n := by
-- proof
  apply DeterminesCoeffInProd_superset'_path hM hMN

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_coeff_eq_of_both_contain_determining_path
  [CommRing R]
  {a : I → PowerSeries R}
  {M K₁ K₂ : Finset I}
  {n : ℕ}
-- given
  (hM : DeterminesCoeffInProd a M n)
  (hMK₁ : M ⊆ K₁)
  (hMK₂ : M ⊆ K₂) :
-- imply
  (∏ i ∈ K₁, a i).coeff n = (∏ i ∈ K₂, a i).coeff n := by
-- proof
  apply coeff_eq_of_both_contain_determining_path hM hMK₁ hMK₂

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_coeff_eq_of_mul_eq_unit_path
  [CommRing R]
  {A B P : PowerSeries R}
  {n : ℕ}
-- given
  (hP : IsUnit (P.coeff 0))
  (h : ∀ m ≤ n, (A * P).coeff m = (B * P).coeff m) :
-- imply
  ∀ m ≤ n, A.coeff m = B.coeff m := by
-- proof
  apply coeff_eq_of_mul_eq_unit_path hP h

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_tprod_congr_path
  [CommRing R]
  {a b : S → PowerSeries R}
-- given
  (hab : a = b)
  (ha : Multipliable a)
  (hb : Multipliable b) :
-- imply
  tprod a ha = tprod b hb := by
-- proof
  apply tprod_congr_path hab ha hb

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_tprod_fiber_eq_tprod_path
  [CommRing R]
-- given
  (a : I × J → PowerSeries R)
  (i : I)
  (ha_fiber : Multipliable (fun s : Subtype (fun p : I × J => Prod.fst p = i) => a s.val))
  (ha_I_i : Multipliable (fun j => a (i, j))) :
-- imply
  tprod (fun s : Subtype (fun p : I × J => Prod.fst p = i) => a s.val) ha_fiber = tprod (fun j => a (i, j)) ha_I_i := by
-- proof
  apply tprod_fiber_eq_tprod_path a i ha_fiber ha_I_i

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
@[path]
private lemma pv_tprod_fiber_eq_tprod_snd_path
  [CommRing R]
-- given
  (a : I × J → PowerSeries R)
  (j : J)
  (ha_fiber : Multipliable (fun s : Subtype (fun p : I × J => Prod.snd p = j) => a s.val))
  (ha_J_j : Multipliable (fun i => a (i, j))) :
-- imply
  tprod (fun s : Subtype (fun p : I × J => Prod.snd p = j) => a s.val) ha_fiber = tprod (fun i => a (i, j)) ha_J_j := by
-- proof
  apply tprod_fiber_eq_tprod_snd_path a j ha_fiber ha_J_j


-- created on 2026-10-23



-- Legacy public API surface: zero-binder aliases to the private path helpers.
/-- For a multipliable family, the `x^n`-coefficient of the infinite product
is well-defined: it equals the `x^n`-coefficient of any finite partial product
that determines it.
(Label: prop.fps.multipliable.prod-wd) -/
public abbrev PowerSeries.multipliable_coeff_eq_of_determines := @_root_.main

/-- The `n`-th coefficient of the infinite product equals the `n`-th coefficient of
any finite partial product that determines it.
(Label: def.fps.multipliable part (b)) -/
public abbrev PowerSeries.tprod_coeff := @_root_.tprod_coeff_path

/-- Helper: (1-a)(1+a) = 1 - a^2 for power series. -/
public abbrev PowerSeries.one_sub_mul_one_add := @_root_.one_sub_mul_one_add_path

/-- Key induction: (1 - X) * ∏_{i=0}^m (1 + X^{2^i}) = 1 - X^{2^{m+1}}. -/
public abbrev PowerSeries.one_sub_X_mul_prod_eq := @_root_.one_sub_X_mul_prod_eq_path

/-- The product of `(1 + x^{2^i})` for `i` from `0` to `m` equals `(1 - x^{2^{m+1}}) / (1 - x)`.
This is the finite version of the binary product identity.
(Label: eq.fps.prod.binary.1) -/
public abbrev PowerSeries.prod_one_add_pow_two_eq := @_root_.prod_one_add_pow_two_eq_path

/-- If `M₁` determines the `x^n` coefficient and `M₁ ⊆ M₂`, then `M₂` also determines it. -/
public abbrev PowerSeries.determinesCoeffInProd_mono := @_root_.determinesCoeffInProd_mono_path

/-- If `M₁` determines the `x^n` coefficient in a sum and `M₁ ⊆ M₂`, then `M₂` also determines it. -/
public abbrev PowerSeries.determinesCoeffInSum_mono := @_root_.determinesCoeffInSum_mono_path

/-- For a finite index set, every coefficient in a product is finitely determined.
(Label: def.fps.xn-coeff-fin-determined) -/
public abbrev PowerSeries.coeffFinitelyDeterminedInProd_of_finite := @_root_.coeffFinitelyDeterminedInProd_of_finite_path

/-- For a finite index set, every coefficient in a sum is finitely determined.
(Label: def.fps.xn-coeff-fin-determined) -/
public abbrev PowerSeries.coeffFinitelyDeterminedInSum_of_finite := @_root_.coeffFinitelyDeterminedInSum_of_finite_path

/-- The empty set determines the `x^n`-coefficient in a sum if and only if
all terms have zero `x^n`-coefficient.
(Label: def.fps.xn-coeff-fin-determined) -/
public abbrev PowerSeries.determinesCoeffInSum_empty_iff := @_root_.determinesCoeffInSum_empty_iff_path

/-- The empty set determines the `x^n`-coefficient in a product if and only if
the product of any finite subset has the same `x^n`-coefficient as 1.
(Label: def.fps.xn-coeff-fin-determined) -/
public abbrev PowerSeries.determinesCoeffInProd_empty_iff := @_root_.determinesCoeffInProd_empty_iff_path

/-- The value of the finitely determined coefficient in a sum is unique:
for any two determining sets, the coefficient values agree.
(Label: def.fps.xn-coeff-fin-determined) -/
public abbrev PowerSeries.coeffFinitelyDeterminedInSum_value_unique := @_root_.coeffFinitelyDeterminedInSum_value_unique_path

/-- The value of the finitely determined coefficient in a product is unique:
for any two determining sets, the coefficient values agree.
(Label: def.fps.xn-coeff-fin-determined) -/
public abbrev PowerSeries.coeffFinitelyDeterminedInProd_value_unique := @_root_.coeffFinitelyDeterminedInProd_value_unique_path

/-- If all but finitely many terms have zero `x^n`-coefficient, then the
`x^n`-coefficient in the sum is finitely determined.
(Label: def.fps.xn-coeff-fin-determined) -/
public abbrev PowerSeries.coeffFinitelyDeterminedInSum_of_finite_support := @_root_.coeffFinitelyDeterminedInSum_of_finite_support_path

/-- A family of FPS is summable if and only if each coefficient in its sum is finitely determined.
(Label: prop.fps.summable=fin-det part (a)) -/
public abbrev PowerSeries.summable_iff_coeff_finitely_determined := @_root_.summable_iff_coeff_finitely_determined_path

/-- For a finite family, the infinite product definition agrees with the finite product.
(Label: prop.fps.multipliable.prod-wd2) -/
public abbrev PowerSeries.tprod_eq_finprod := @_root_.tprod_eq_finprod_path

/-- An `x^n`-approximator is also an `x^m`-approximator for any `m ≤ n`.
(Label: def.fps.infprod-approx) -/
public abbrev PowerSeries.isXnApproximator_mono := @_root_.isXnApproximator_mono_path

/-- If `M` is an `x^n`-approximator and `M ⊆ N`, then `N` is also an `x^n`-approximator.
(Label: def.fps.infprod-approx) -/
public abbrev PowerSeries.isXnApproximator_superset := @_root_.isXnApproximator_superset_path

/-- The empty set is an `x^n`-approximator if and only if all `a_i = 1`.
More precisely, if the family has all entries equal to 1, then ∅ is an approximator.
(Label: def.fps.infprod-approx) -/
public abbrev PowerSeries.isXnApproximator_empty_of_forall_eq_one := @_root_.isXnApproximator_empty_of_forall_eq_one_path

/-- An `x^n`-approximator always determines the `x^n`-coefficient.
(Label: def.fps.infprod-approx) -/
public abbrev PowerSeries.isXnApproximator_determines_coeff := @_root_.isXnApproximator_determines_coeff_path

/-- For a multipliable family, there exists an `x^n`-approximator for each `n`.
(Label: lem.fps.mulable.approx) -/
public abbrev PowerSeries.exists_xn_approximator := @_root_.exists_xn_approximator_path

/-- If `f` has zero coefficients for `x^0, ..., x^n`, then multiplying by `(1 + f)`
doesn't change the first `n+1` coefficients.
(Label: lem.fps.prod.irlv.1) -/
public abbrev PowerSeries.coeff_mul_one_add_eq_of_coeff_zero := @_root_.coeff_mul_one_add_eq_of_coeff_zero_path

/-- Extension of the irrelevant factor lemma to finite products.
(Label: lem.fps.prod.irlv.fin) -/
public abbrev PowerSeries.coeff_mul_prod_one_add_eq := @_root_.coeff_mul_prod_one_add_eq_path

/-- If `(f_i)_{i ∈ I}` is a summable family of FPS, then `(1 + f_i)_{i ∈ I}` is multipliable.
This is the main criterion for multipliability.
(Label: thm.fps.1+f-mulable) -/
public abbrev PowerSeries.multipliable_one_add_of_summable := @_root_.multipliable_one_add_of_summable_path

/-- If all but finitely many entries of a family equal `1`, the family is multipliable.
(Label: prop.fps.1-mulable) -/
public abbrev PowerSeries.multipliable_of_finite_ne_one := @_root_.multipliable_of_finite_ne_one_path

@[simp]
public abbrev PowerSeries.multipliable_const_one := @_root_.multipliable_const_one_path

@[simp]
public abbrev PowerSeries.tprod_const_one := @_root_.tprod_const_one_path

@[simp]
public abbrev PowerSeries.multipliable_empty := @_root_.multipliable_empty_path

@[simp]
public abbrev PowerSeries.tprod_empty := @_root_.tprod_empty_path

@[simp]
public abbrev PowerSeries.multipliable_singleton := @_root_.multipliable_singleton_path

@[simp]
public abbrev PowerSeries.tprod_singleton := @_root_.tprod_singleton_path

/-- If a family contains `0` as an entry, it is multipliable (and the product is `0`).
(Label: rmk.fps.0-mulable) -/
public abbrev PowerSeries.multipliable_of_zero_mem := @_root_.multipliable_of_zero_mem_path

/-- The family `(1 + x^{2^i})_{i ∈ ℕ}` is multipliable. -/
public abbrev PowerSeries.multipliable_one_add_pow_two := @_root_.multipliable_one_add_pow_two_path

/-- Helper lemma: multiplying by (1 + X^k) doesn't change coefficients < k. -/
public abbrev PowerSeries.coeff_mul_one_add_X_pow' := @_root_.coeff_mul_one_add_X_pow'_path

/-- Helper lemma: Finset.range (n + 1) determines the n-th coefficient for the binary product family. -/
public abbrev PowerSeries.range_determines_coeff_one_add_pow_two' := @_root_.range_determines_coeff_one_add_pow_two'_path

/-- Helper lemma: (1 - X^k) * f has the same n-th coefficient as f when k > n. -/
public abbrev PowerSeries.coeff_one_sub_X_pow_mul' := @_root_.coeff_one_sub_X_pow_mul'_path

/-- The infinite product `∏_{i ∈ ℕ} (1 + x^{2^i})` equals `1/(1-x)`.
This relates to the unique binary representation of natural numbers:
each natural number can be written uniquely as a sum of distinct powers of 2.
(Label: eq.fps.prod.binary.2) -/
public abbrev PowerSeries.tprod_one_add_pow_two_eq := @_root_.tprod_one_add_pow_two_eq_path

/-- If the subfamilies over `J` and `I \ J` are multipliable, then the entire family
is multipliable.
(Label: prop.fps.union-mulable part (a)) -/
public abbrev PowerSeries.multipliable_of_union := @_root_.multipliable_of_union_path

/-- The product over `I` equals the product of subproducts over `J` and `I \ J`.
(Label: prop.fps.union-mulable part (b)) -/
public abbrev PowerSeries.tprod_eq_tprod_mul_tprod := @_root_.tprod_eq_tprod_mul_tprod_path

/-- If `(a_i)` and `(b_i)` are multipliable, then so is `(a_i * b_i)`.
(Label: prop.fps.prod-mulable part (a))

The proof follows the detailed proof in Section sec.details.gf.prod:
1. Get x^n-approximators U and V for families a and b respectively
2. Let M = U ∪ V
3. Show M determines the x^n coefficient for (a_i * b_i)
4. Use the fact that if two pairs of FPS agree up to degree n,
   their products also agree up to degree n -/
public abbrev PowerSeries.multipliable_mul := @_root_.multipliable_mul_path

/-- The product of `(a_i * b_i)` equals the product of products.
(Label: prop.fps.prod-mulable part (b)) -/
public abbrev PowerSeries.tprod_mul_eq_mul_tprod := @_root_.tprod_mul_eq_mul_tprod_path

/-- If `(a_i)` and `(b_i)` are multipliable and each `b_i` is invertible,
then `(a_i / b_i)` is multipliable.
(Label: prop.fps.div-mulable part (a))

The proof is similar to multipliable_mul, using the additional fact that
if two FPS agree up to degree n and both have invertible constant terms,
then their Ring.inverses also agree up to degree n. -/
public abbrev PowerSeries.multipliable_div := @_root_.multipliable_div_path

/-- Key fact: for finite products, inverse distributes (for commutative rings). -/
public abbrev PowerSeries.finset_prod_inverse := @_root_.finset_prod_inverse_path

/-- For finite products with multiplication by inverses. -/
public abbrev PowerSeries.finset_prod_mul_inverse := @_root_.finset_prod_mul_inverse_path

/-- If two power series agree up to degree n and have invertible constant terms,
then their Ring.inverses also agree up to degree n. -/
public abbrev PowerSeries.coeff_invOfUnit_eq_of_coeff_eq := @_root_.coeff_invOfUnit_eq_of_coeff_eq_path

/-- Corollary for Ring.inverse: if power series agree up to degree n, their inverses do too. -/
public abbrev PowerSeries.coeff_Ring_inverse_eq_of_coeff_eq := @_root_.coeff_Ring_inverse_eq_of_coeff_eq_path

/-- Coefficients of products agree if factors agree up to that degree. -/
public abbrev PowerSeries.coeff_mul_eq_of_coeff_eq' := @_root_.coeff_mul_eq_of_coeff_eq'_path

/-- Constant coefficient of finite product. -/
public abbrev PowerSeries.constantCoeff_prod := @_root_.constantCoeff_prod_path

/-- IsUnit of constant coefficient of finite product. -/
public abbrev PowerSeries.isUnit_constantCoeff_prod := @_root_.isUnit_constantCoeff_prod_path

/-- The product of `(a_i / b_i)` equals the quotient of products.
(Label: prop.fps.div-mulable part (b)) -/
public abbrev PowerSeries.tprod_div_eq_div_tprod := @_root_.tprod_div_eq_div_tprod_path

/-- Helper: finite product of invertible FPS is invertible. -/
public abbrev PowerSeries.isUnit_coeff_zero_prod := @_root_.isUnit_coeff_zero_prod_path

/-- Helper: isUnit implies invertible as FPS. -/
public abbrev PowerSeries.isUnit_prod_of_forall_isUnit_coeff := @_root_.isUnit_prod_of_forall_isUnit_coeff_path

/-- Helper: if M determines coefficient n, then any superset also determines it. -/
public abbrev PowerSeries.DeterminesCoeffInProd.superset' := @_root_.DeterminesCoeffInProd_superset'_path

/-- Helper: if M determines coefficient n for the full family,
then for any supersets K₁, K₂ of M, (∏ K₁).coeff n = (∏ K₂).coeff n. -/
public abbrev PowerSeries.coeff_eq_of_both_contain_determining := @_root_.coeff_eq_of_both_contain_determining_path

/-- Helper: if (A * P).coeff m = (B * P).coeff m for all m ≤ n and P.coeff 0 is a unit,
then A.coeff m = B.coeff m for all m ≤ n. This is useful for "canceling" a common factor
when comparing products that differ only in one fiber. -/
public abbrev PowerSeries.coeff_eq_of_mul_eq_unit := @_root_.coeff_eq_of_mul_eq_unit_path

/-- Key lemma: If U is an x^n-approximator for the full family, and all FPS are invertible,
then U ∩ J is an x^n-approximator for the subfamily J.
This is Lemma lem.fps.prods-mulable-subfams-appr from the tex source.
The invertibility assumption is essential for this lemma. -/
public abbrev PowerSeries.isXnApproximator_inter_subfamily := @_root_.isXnApproximator_inter_subfamily_path

/-- If `(a_i)_{i ∈ I}` is a multipliable family of invertible FPS, then any
subfamily is also multipliable.
(Label: prop.fps.prods-mulable-subfams) -/
public abbrev PowerSeries.multipliable_subfamily := @_root_.multipliable_subfamily_path

/-- Reindexing a multipliable family via a bijection preserves multipliability.
(Label: prop.fps.prods-mulable-rules.reindex) -/
public abbrev PowerSeries.multipliable_reindex := @_root_.multipliable_reindex_path

/-- Reindexing a multipliable family via a bijection preserves the product.
(Label: prop.fps.prods-mulable-rules.reindex) -/
public abbrev PowerSeries.tprod_reindex := @_root_.tprod_reindex_path

/-- The family of subproducts indexed by fibers is multipliable.
(Label: prop.fps.prods-mulable-rules.SW1)

This theorem proves that if a family `(a_s)_{s ∈ S}` of power series is multipliable,
and each fiber `{s : f s = w}` gives a multipliable subfamily, then the family of
fiber products `(tprod_{s : f s = w} a_s)_{w ∈ W}` is also multipliable.

**Note:** The TeX source proof uses Lemma lem.fps.prods-mulable-subfams-appr which
requires invertibility. This Lean proof uses a different approach that avoids the
invertibility assumption: instead of showing each fiber's tprod is x^n-equivalent to 1
(which requires invertibility to "cancel" other fibers), we directly relate the outer
product to the full product via unions of fiber approximators. -/
public abbrev PowerSeries.multipliable_prod_fibers := @_root_.multipliable_prod_fibers_path

/-- The family of subproducts indexed by fibers is multipliable (invertible case).
(Label: prop.fps.prods-mulable-rules.SW1)

This is a version of `multipliable_prod_fibers` with an invertibility assumption that
enables a complete proof. The tex source proof implicitly uses invertibility through
Lemma `lem.fps.prods-mulable-subfams-appr`.

When all FPS in the family have unit constant term, we can use `coeff_eq_of_mul_eq_unit`
to cancel common factors and relate fiber products. -/
public abbrev PowerSeries.multipliable_prod_fibers_inv := @_root_.multipliable_prod_fibers_inv_path

/-- A multipliable product can be broken into subproducts indexed by a map.
(Label: prop.fps.prods-mulable-rules.SW1)

This theorem states that if `(a_s)_{s ∈ S}` is a multipliable family of FPS, then the infinite
product can be computed by first grouping elements by their image under `f : S → W`, computing
the infinite product within each fiber, and then taking the infinite product of those results.

**Proof approach:** Rather than trying to show that `U ∩ fiber(w)` determines the coefficient
in the fiber product (which requires invertibility to "cancel" other fibers), we use proper
approximators `M_w` for each fiber from `ha_fibers`, and relate everything through the full
product approximator. This approach follows `multipliable_prod_fibers`. -/
public abbrev PowerSeries.tprod_eq_tprod_fibers := @_root_.tprod_eq_tprod_fibers_path

/-- A multipliable product can be broken into subproducts indexed by a map (invertible case).
(Label: prop.fps.prods-mulable-rules.SW1)

This is a version of `tprod_eq_tprod_fibers` with an invertibility assumption that
enables a complete proof. The tex source proof implicitly uses invertibility through
Lemma `lem.fps.prods-mulable-subfams-appr`.

When all FPS in the family have unit constant term, we can use `coeff_eq_of_mul_eq_unit`
to cancel common factors and relate fiber products. -/
public abbrev PowerSeries.tprod_eq_tprod_fibers_inv := @_root_.tprod_eq_tprod_fibers_inv_path

/-- Congruence lemma for tprod: equal families have equal products. -/
public abbrev PowerSeries.tprod_congr := @_root_.tprod_congr_path

/-- The tprod over a fiber of `Prod.fst` equals the tprod over `J`. -/
public abbrev PowerSeries.tprod_fiber_eq_tprod := @_root_.tprod_fiber_eq_tprod_path

/-- Fubini rule: the iterated product over `I` then `J` is multipliable.
(Label: prop.fps.prods-mulable-rules.fubini1) -/
public abbrev PowerSeries.multipliable_tprod_fubini := @_root_.multipliable_tprod_fubini_path

/-- Fubini rule: products over `I × J` can be computed as iterated products.
(Label: prop.fps.prods-mulable-rules.fubini1) -/
public abbrev PowerSeries.tprod_fubini := @_root_.tprod_fubini_path

/-- The tprod over a fiber of `Prod.snd` equals the tprod over `I`. -/
public abbrev PowerSeries.tprod_fiber_eq_tprod_snd := @_root_.tprod_fiber_eq_tprod_snd_path

/-- Fubini rule (J-first version): the iterated product over `J` then `I` is multipliable.
(Label: prop.fps.prods-mulable-rules.fubini1) -/
public abbrev PowerSeries.multipliable_tprod_fubini_J := @_root_.multipliable_tprod_fubini_J_path

/-- Fubini rule (J-first version): products over `I × J` can be computed as iterated products
over `J` then `I`.
(Label: prop.fps.prods-mulable-rules.fubini1) -/
public abbrev PowerSeries.tprod_fubini_J := @_root_.tprod_fubini_J_path

/-- Full Fubini rule: products over `I × J` can be computed as iterated products in either order.

This combines both directions of the Fubini rule:
- `∏_{(i,j) ∈ I × J} a_{(i,j)} = ∏_{i ∈ I} ∏_{j ∈ J} a_{(i,j)}`
- `∏_{(i,j) ∈ I × J} a_{(i,j)} = ∏_{j ∈ J} ∏_{i ∈ I} a_{(i,j)}`

(Label: prop.fps.prods-mulable-rules.fubini1) -/
public abbrev PowerSeries.tprod_fubini_full := @_root_.tprod_fubini_full_path

/-- Fubini rule for invertible FPS: no additional multipliability assumptions needed.
(Label: prop.fps.prods-mulable-rules.fubini) -/
public abbrev PowerSeries.fubini_prod_invertible := @_root_.fubini_prod_invertible_path

/-- If `M` is an `x^n`-approximator, then any finite superset `J` gives the same
first `n+1` coefficients.
(Label: prop.fps.infprod-approx-xneq part (a)) -/
public abbrev PowerSeries.xn_approximator_superset := @_root_.xn_approximator_superset_path

/-- For a multipliable family, the infinite product's coefficients match those of any approximator.
(Label: prop.fps.infprod-approx-xneq part (b)) -/
public abbrev PowerSeries.tprod_coeff_eq_approximator := @_root_.tprod_coeff_eq_approximator_path

/-- If `M` is an `x^n`-approximator, then any finite superset `J` gives an x^n-equivalent
finite product.
(Label: prop.fps.infprod-approx-xneq part (a))

This is the x^n-equivalence form of the approximator property: for any finite
`J ⊇ M`, we have `∏_{i∈J} a_i ≡[x^n] ∏_{i∈M} a_i`. -/
public abbrev PowerSeries.xn_approximator_superset_xnEquiv := @_root_.xn_approximator_superset_xnEquiv_path

/-- For a multipliable family, the infinite product is x^n-equivalent to the product
over any x^n-approximator.
(Label: prop.fps.infprod-approx-xneq part (b))

This is the x^n-equivalence form: if `M` is an x^n-approximator for a multipliable
family `(a_i)_{i∈I}`, then `∏_{i∈I} a_i ≡[x^n] ∏_{i∈M} a_i`. -/
public abbrev PowerSeries.tprod_xnEquiv_approximator := @_root_.tprod_xnEquiv_approximator_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_prod_one_add_pow_two_eq := @_root_.ip_prod_one_add_pow_two_eq_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_determinesCoeffInProd_mono := @_root_.ip_determinesCoeffInProd_mono_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_determinesCoeffInSum_mono := @_root_.ip_determinesCoeffInSum_mono_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_coeffFinitelyDeterminedInProd_of_finite := @_root_.ip_coeffFinitelyDeterminedInProd_of_finite_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_coeffFinitelyDeterminedInSum_of_finite := @_root_.ip_coeffFinitelyDeterminedInSum_of_finite_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_determinesCoeffInSum_empty_iff := @_root_.ip_determinesCoeffInSum_empty_iff_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_determinesCoeffInProd_empty_iff := @_root_.ip_determinesCoeffInProd_empty_iff_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_coeffFinitelyDeterminedInSum_value_unique := @_root_.ip_coeffFinitelyDeterminedInSum_value_unique_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_coeffFinitelyDeterminedInProd_value_unique := @_root_.ip_coeffFinitelyDeterminedInProd_value_unique_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_coeffFinitelyDeterminedInSum_of_finite_support := @_root_.ip_coeffFinitelyDeterminedInSum_of_finite_support_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_summable_iff_coeff_finitely_determined := @_root_.ip_summable_iff_coeff_finitely_determined_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_coeff_eq_of_determines := @_root_.ip_multipliable_coeff_eq_of_determines_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_coeff := @_root_.ip_tprod_coeff_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_eq_finprod := @_root_.ip_tprod_eq_finprod_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_isXnApproximator_mono := @_root_.ip_isXnApproximator_mono_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_isXnApproximator_superset := @_root_.ip_isXnApproximator_superset_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_isXnApproximator_empty_of_forall_eq_one := @_root_.ip_isXnApproximator_empty_of_forall_eq_one_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_isXnApproximator_determines_coeff := @_root_.ip_isXnApproximator_determines_coeff_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_exists_xn_approximator := @_root_.ip_exists_xn_approximator_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_coeff_mul_one_add_eq_of_coeff_zero := @_root_.ip_coeff_mul_one_add_eq_of_coeff_zero_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_coeff_mul_prod_one_add_eq := @_root_.ip_coeff_mul_prod_one_add_eq_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_one_add_of_summable := @_root_.ip_multipliable_one_add_of_summable_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_of_finite_ne_one := @_root_.ip_multipliable_of_finite_ne_one_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_const_one := @_root_.ip_multipliable_const_one_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_const_one := @_root_.ip_tprod_const_one_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_empty := @_root_.ip_multipliable_empty_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_empty := @_root_.ip_tprod_empty_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_singleton := @_root_.ip_multipliable_singleton_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_singleton := @_root_.ip_tprod_singleton_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_of_zero_mem := @_root_.ip_multipliable_of_zero_mem_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_one_add_pow_two := @_root_.ip_multipliable_one_add_pow_two_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_one_add_pow_two_eq := @_root_.ip_tprod_one_add_pow_two_eq_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_of_union := @_root_.ip_multipliable_of_union_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_eq_tprod_mul_tprod := @_root_.ip_tprod_eq_tprod_mul_tprod_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_mul := @_root_.ip_multipliable_mul_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_mul_eq_mul_tprod := @_root_.ip_tprod_mul_eq_mul_tprod_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_div := @_root_.ip_multipliable_div_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_div_eq_div_tprod := @_root_.ip_tprod_div_eq_div_tprod_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_isXnApproximator_inter_subfamily := @_root_.ip_isXnApproximator_inter_subfamily_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_subfamily := @_root_.ip_multipliable_subfamily_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_reindex := @_root_.ip_multipliable_reindex_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_reindex := @_root_.ip_tprod_reindex_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_prod_fibers := @_root_.ip_multipliable_prod_fibers_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_prod_fibers_inv := @_root_.ip_multipliable_prod_fibers_inv_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_eq_tprod_fibers := @_root_.ip_tprod_eq_tprod_fibers_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_eq_tprod_fibers_inv := @_root_.ip_tprod_eq_tprod_fibers_inv_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_tprod_fubini := @_root_.ip_multipliable_tprod_fubini_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_fubini := @_root_.ip_tprod_fubini_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_multipliable_tprod_fubini_J := @_root_.ip_multipliable_tprod_fubini_J_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_fubini_J := @_root_.ip_tprod_fubini_J_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_fubini_full := @_root_.ip_tprod_fubini_full_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_fubini_prod_invertible := @_root_.ip_fubini_prod_invertible_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_xn_approximator_superset := @_root_.ip_xn_approximator_superset_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_coeff_eq_approximator := @_root_.ip_tprod_coeff_eq_approximator_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_xn_approximator_superset_xnEquiv := @_root_.ip_xn_approximator_superset_xnEquiv_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev ip_tprod_xnEquiv_approximator := @_root_.ip_tprod_xnEquiv_approximator_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_one_sub_mul_one_add := @_root_.pv_one_sub_mul_one_add_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_one_sub_X_mul_prod_eq := @_root_.pv_one_sub_X_mul_prod_eq_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_coeff_mul_one_add_X_pow' := @_root_.pv_coeff_mul_one_add_X_pow'_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_range_determines_coeff_one_add_pow_two' := @_root_.pv_range_determines_coeff_one_add_pow_two'_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_coeff_one_sub_X_pow_mul' := @_root_.pv_coeff_one_sub_X_pow_mul'_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_finset_prod_inverse := @_root_.pv_finset_prod_inverse_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_finset_prod_mul_inverse := @_root_.pv_finset_prod_mul_inverse_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_coeff_invOfUnit_eq_of_coeff_eq := @_root_.pv_coeff_invOfUnit_eq_of_coeff_eq_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_coeff_Ring_inverse_eq_of_coeff_eq := @_root_.pv_coeff_Ring_inverse_eq_of_coeff_eq_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_coeff_mul_eq_of_coeff_eq' := @_root_.pv_coeff_mul_eq_of_coeff_eq'_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_constantCoeff_prod := @_root_.pv_constantCoeff_prod_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_isUnit_constantCoeff_prod := @_root_.pv_isUnit_constantCoeff_prod_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_isUnit_coeff_zero_prod := @_root_.pv_isUnit_coeff_zero_prod_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_isUnit_prod_of_forall_isUnit_coeff := @_root_.pv_isUnit_prod_of_forall_isUnit_coeff_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_superset' := @_root_.pv_superset'_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_coeff_eq_of_both_contain_determining := @_root_.pv_coeff_eq_of_both_contain_determining_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_coeff_eq_of_mul_eq_unit := @_root_.pv_coeff_eq_of_mul_eq_unit_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_tprod_congr := @_root_.pv_tprod_congr_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_tprod_fiber_eq_tprod := @_root_.pv_tprod_fiber_eq_tprod_path

/--
[InfiniteProducts](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/FPS/InfiniteProducts.lean)
-/
public abbrev pv_tprod_fiber_eq_tprod_snd := @_root_.pv_tprod_fiber_eq_tprod_snd_path
