module
public import Lemma.Measure.ArgsIndentedPropertyMeasurePiFun_ToMeasure.PMF.EqSum
public import Lemma.Finset.AbsAddMulInv_LogSum_MulMultinomialUniv_Prod_Pow.le.DivMulCard_AddAddLogAdd_1DivLog_2.All_ImpLtS0.Nonempty.All_EqSum.Lt0
open ENNReal Fin Finset MeasureTheory Real Measure


private lemma disjoint_empiricalSet
  [Fintype α] [DecidableEq α]
  {c d : α → ℕ}
-- given
  (n : ℕ)
  (h_ne : c ≠ d) :
-- imply
  Disjoint (empiricalSet n c : Set (Fin n → α)) (empiricalSet n d : Set (Fin n → α)) := by
-- proof
  rw [Set.disjoint_left]
  intro ω hc hd
  apply h_ne
  ext a
  simp only [empiricalSet, mem_coe, mem_filter, mem_univ, true_and] at hc hd
  exact (hc a).symm.trans (hd a)

private lemma pairwise_empiricalSet
  [Fintype α] [DecidableEq α]
-- given
  (n : ℕ)
  (s : Finset (α → ℕ)) :
-- imply
  Set.PairwiseDisjoint (s : Set (α → ℕ)) (fun c => (empiricalSet n c : Set (Fin n → α))) := by
-- proof
  intro c _ d _ hne
  apply disjoint_empiricalSet n hne

private lemma empiricalSet_eq
  [Fintype α] [DecidableEq α]
-- given
  (n : ℕ)
  (c : α → ℕ) :
-- imply
  (empiricalSet n c : Set (Fin n → α)) = {ω | ∀ a, countVec ω a = c a} := by
-- proof
  ext ω
  simp [empiricalSet]

private lemma measure_union
  [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {n : ℕ}
  {s : Finset (α → ℕ)}
-- given
  (h_s : ∀ c ∈ s, ∑ a, c a = n)
  (μ : PMF α) :
-- imply
  (Measure.pi fun _ : Fin n => μ.toMeasure) (⋃ c ∈ s, (empiricalSet n c : Set (Fin n → α))) =
    ∑ c ∈ s, (Nat.multinomial univ c : ℝ₊) * ∏ a, μ a ^ c a := by
-- proof
  rw [measure_biUnion_finset (pairwise_empiricalSet n s) (fun c _ => (empiricalSet n c).measurableSet)]
  refine sum_congr rfl fun c hc => ?_
  rw [empiricalSet_eq n c]
  apply ArgsIndentedPropertyMeasurePiFun_ToMeasure.PMF.EqSum (h_s c hc) μ

private lemma mass_ne_top
  [Fintype α] [DecidableEq α]
-- given
  (μ : PMF α)
  (c : α → ℕ) :
-- imply
  (Nat.multinomial univ c : ℝ₊) * ∏ a, μ a ^ c a ≠ ⊤ := by
-- proof
  apply mul_ne_top
  ·
    apply natCast_ne_top
  ·
    apply prod_ne_top
    intro a _
    apply pow_ne_top
    apply μ.apply_ne_top

private lemma toReal_union
  [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {n : ℕ}
  {s : Finset (α → ℕ)}
-- given
  (h_s : ∀ c ∈ s, ∑ a, c a = n)
  (μ : PMF α) :
-- imply
  ((Measure.pi fun _ : Fin n => μ.toMeasure) (⋃ c ∈ s, (empiricalSet n c : Set (Fin n → α)))).toReal =
    ∑ c ∈ s, (Nat.multinomial univ c : ℝ) * ∏ a, (μ a).toReal ^ c a := by
-- proof
  rw [measure_union (s := s) h_s μ, toReal_sum (fun c _ => mass_ne_top μ c)]
  refine sum_congr rfl fun c _ => ?_
  simp only [toReal_mul, toReal_natCast, toReal_prod, toReal_pow]

private lemma log_prob
  [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [NeZero (n : ℕ)]
  {s : Finset (α → ℕ)} {μ : PMF α}
-- given
  (h_s : ∀ c ∈ s, ∑ a, c a = n)
  (h_ne : s.Nonempty)
  (h_μ : ∀ c ∈ s, ∀ a, c a > 0 → (μ a).toReal > 0) :
-- imply
  (|(n : ℝ)⁻¹ * log (((Measure.pi fun _ : Fin n => μ.toMeasure) (⋃ c ∈ s, (empiricalSet n c : Set (Fin n → α)))).toReal) + s.inf' h_ne (fun c => ∑ a, (c a : ℝ) / n * log ((c a : ℝ) / n / (μ a).toReal))|) ≤
    (Fintype.card α : ℝ) * (log (n + 1) + log n / 2 + 1) / n := by
-- proof
  rw [toReal_union (s := s) h_s μ]
  apply AbsAddMulInv_LogSum_MulMultinomialUniv_Prod_Pow.le.DivMulCard_AddAddLogAdd_1DivLog_2.All_ImpLtS0.Nonempty.All_EqSum.Lt0
    h_s h_ne h_μ

/--
The product measure of a nonempty union of empirical types has logarithmic probability
`-inf KL(c/n ‖ μ)`, up to `|α| (log (n + 1) + log n / 2 + 1) / n`.
-/
@[path]
private lemma main
  [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [NeZero (n : ℕ)]
  {s : Finset (α → ℕ)} {μ : PMF α}
-- given
  (h_s : ∀ c ∈ s, ∑ a, c a = n)
  (h_ne : s.Nonempty)
  (h_μ : ∀ c ∈ s, ∀ a, c a > 0 → (μ a).toReal > 0) :
-- imply
  (|(n : ℝ)⁻¹ * log (((Measure.pi fun _ : Fin n => μ.toMeasure) (⋃ c ∈ s, (empiricalSet n c : Set (Fin n → α)))).toReal) + s.inf' h_ne (fun c => ∑ a, (c a : ℝ) / n * log ((c a : ℝ) / n / (μ a).toReal))|) ≤
    (Fintype.card α : ℝ) * (log (n + 1) + log n / 2 + 1) / n :=
-- proof
  log_prob h_s h_ne h_μ


-- created on 2026-11-02
-- updated on 2026-12-21
