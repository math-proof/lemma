module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProjectionTheory.code.CellDecomposition
open Finset Set MvPolynomial CellDecomposition Classical


/--
[polyCell_isOpen](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/CellDecomposition.lean)
-/
@[path]
private lemma main
  {k : ℕ}
  {p : Fin k → MvPolynomial (Fin 2) ℝ}
  {σ : Fin k → Bool} :
-- imply
  IsOpen (polyCell p σ) := by
-- proof
  apply isOpen_iInter_of_finite; intro i
  split_ifs
  · exact isOpen_lt continuous_const (continuous_eval _)
  · exact isOpen_lt (continuous_eval _) continuous_const

/--
[polyWall_isClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/CellDecomposition.lean)
-/
@[path]
private lemma polyWall_isClosed
  {k : ℕ}
  {p : Fin k → MvPolynomial (Fin 2) ℝ} :
-- imply
  IsClosed (polyWall p) := by
-- proof
  apply isClosed_iUnion_of_finite; intro i
  exact isClosed_eq (continuous_eval _) continuous_const

/--
[polyWall_union_cells](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/CellDecomposition.lean)
-/
@[path]
private lemma polyWall_union_cells
  {k : ℕ}
  {p : Fin k → MvPolynomial (Fin 2) ℝ} :
-- imply
  polyWall p ∪ ⋃ σ : Fin k → Bool, polyCell p σ = univ := by
-- proof
  ext x; simp only [mem_union, mem_iUnion, mem_univ, iff_true]
  if h : ∃ i, eval x (p i) = 0 then
    left; exact mem_iUnion.mpr (h.imp fun i hi => hi)
  else
    right; push Not at h
    refine ⟨fun i => decide (eval x (p i) > 0), ?_⟩
    simp only [polyCell, mem_iInter, decide_eq_true_eq]
    intro i; have hi := h i
    split_ifs with hpos
    · exact hpos
    ·
      push Not at hpos
      exact lt_of_le_of_ne hpos hi

/--
[polyCell_pairwise_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/CellDecomposition.lean)
-/
@[path]
private lemma polyCell_pairwise_disjoint
  {k : ℕ}
  {p : Fin k → MvPolynomial (Fin 2) ℝ} :
-- imply
  Pairwise fun σ τ : Fin k → Bool => Disjoint (polyCell p σ) (polyCell p τ) := by
-- proof
  intro σ τ hne; rw [Set.disjoint_left]
  intro x hx hτ
  simp only [polyCell, mem_iInter] at hx hτ
  apply hne; funext i
  have hxi := hx i; have hτi := hτ i
  cases hσ : σ i <;> cases hτ' : τ i <;> simp_all <;> linarith

/--
[polyCell_disjoint_wall](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/CellDecomposition.lean)
-/
@[path]
private lemma polyCell_disjoint_wall
  {k : ℕ}
  {p : Fin k → MvPolynomial (Fin 2) ℝ}
  {σ : Fin k → Bool} :
-- imply
  Disjoint (polyCell p σ) (polyWall p) := by
-- proof
  rw [Set.disjoint_left]; intro x hx hw
  simp only [polyCell, mem_iInter] at hx
  simp only [polyWall, mem_iUnion] at hw
  obtain ⟨i, hi⟩ := hw
  have hxi := hx i
  cases hσi : σ i <;> simp_all <;> linarith

/--
[signPatternCell_snoc_true_subset](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/CellDecomposition.lean)
-/
@[path]
private lemma signPatternCell_snoc_true_subset
  {X : Finset (Fin 2 → ℝ)}
  {k : ℕ}
  {p : Fin k → MvPolynomial (Fin 2) ℝ}
  {q : MvPolynomial (Fin 2) ℝ}
  {σ : Fin k → Bool} :
-- imply
  signPatternCell X (Fin.snoc p q) (Fin.snoc σ true) ⊆ (signPatternCell X p σ).filter (fun x => eval x q > 0) := by
-- proof
  intro x hx; simp only [signPatternCell, Finset.mem_filter] at hx ⊢
  refine ⟨⟨hx.1, fun i => ?_⟩, ?_⟩
  ·
    have := hx.2 (Fin.castSucc i); simp [Fin.snoc_castSucc] at this; exact this
  ·
    have := hx.2 (Fin.last k); simp [Fin.snoc_last] at this; exact this

/--
[signPatternCell_snoc_false_subset](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/CellDecomposition.lean)
-/
@[path]
private lemma signPatternCell_snoc_false_subset
  {X : Finset (Fin 2 → ℝ)}
  {k : ℕ}
  {p : Fin k → MvPolynomial (Fin 2) ℝ}
  {q : MvPolynomial (Fin 2) ℝ}
  {σ : Fin k → Bool} :
-- imply
  signPatternCell X (Fin.snoc p q) (Fin.snoc σ false) ⊆ (signPatternCell X p σ).filter (fun x => eval x q < 0) := by
-- proof
  intro x hx; simp only [signPatternCell, Finset.mem_filter] at hx ⊢
  refine ⟨⟨hx.1, fun i => ?_⟩, ?_⟩
  ·
    have := hx.2 (Fin.castSucc i); simp [Fin.snoc_castSucc] at this; exact this
  ·
    have := hx.2 (Fin.last k); simp [Fin.snoc_last] at this; exact this

/--
[degree_bound_step](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/CellDecomposition.lean)
-/
@[path]
private lemma degree_bound_step
  {j : ℕ} :
-- imply
  2 ^ j ≤ (2 ^ ((j + 1) / 2)) ^ 2 := by
-- proof
  have h : j ≤ 2 * ((j + 1) / 2) := by omega
  calc
    _ ≤ 2 ^ (2 * ((j + 1) / 2)) := Nat.pow_le_pow_right (by norm_num) h
    _ = (2 ^ ((j + 1) / 2)) ^ 2 := by ring

/--
[card_fin_bool_fun](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/CellDecomposition.lean)
-/
@[path]
private lemma card_fin_bool_fun
  {k : ℕ} :
-- imply
  Fintype.card (Fin k → Bool) = 2 ^ k := by
-- proof
  simp [Fintype.card_fin, Fintype.card_bool]

/--
[degree_sum_bound_even](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/CellDecomposition.lean)
-/
@[path]
private lemma degree_sum_bound_even
  {m : ℕ} :
-- imply
  ∑ j ∈ Finset.range (2 * m), 2 ^ ((j + 1) / 2) = 3 * (2 ^ m - 1) := by
-- proof
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h2 : (2 * m + 0 + 1) / 2 = m := by omega
    rw [h1, h2]; ring_nf; omega

/--
[degree_sum_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/CellDecomposition.lean)
-/
@[path]
private lemma degree_sum_bound
  {k : ℕ} :
-- imply
  ∑ j ∈ Finset.range k, 2 ^ ((j + 1) / 2) ≤ 4 * 2 ^ (k / 2) := by
-- proof
  obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd k
  ·
    have hk : k = 2 * m := by omega
    rw [hk, degree_sum_bound_even]
    have h : 2 * m / 2 = m := by omega
    rw [h]; omega
  ·
    have hk : k = 2 * m + 1 := by omega
    rw [hk, show 2 * m + 1 = (2 * m) + 1 by ring,
      Finset.sum_range_succ, degree_sum_bound_even]
    have h1 : (2 * m + 0 + 1) / 2 = m := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h1]; omega

/--
[two_pow_log_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/CellDecomposition.lean)
-/
@[path]
private lemma two_pow_log_bound
  {s : ℕ} :
-- imply
  s ^ 2 ≤ 2 ^ (2 * Nat.log 2 s + 2) := by
-- proof
  have h1 : s ≤ 2 ^ (Nat.log 2 s + 1) := (Nat.lt_pow_succ_log_self (by norm_num) s).le
  calc
    _ ≤ (2 ^ (Nat.log 2 s + 1)) ^ 2 := Nat.pow_le_pow_left h1 _
    _ = 2 ^ (2 * Nat.log 2 s + 2) := by ring

/--
[two_pow_half_log_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/CellDecomposition.lean)
-/
@[path]
private lemma two_pow_half_log_bound
  {s : ℕ}
-- given
  (hs : 1 ≤ s) :
-- imply
  2 ^ ((2 * Nat.log 2 s + 2) / 2) ≤ 2 * s := by
-- proof
  have h : (2 * Nat.log 2 s + 2) / 2 = Nat.log 2 s + 1 := by omega
  rw [h]
  have : 2 ^ Nat.log 2 s ≤ s :=
    Nat.pow_log_le_self 2 (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hs))
  calc
    _ = 2 * 2 ^ Nat.log 2 s := by ring
    _ ≤ 2 * s := by linarith

/-! Iterated polynomial ham-sandwich bisection. For any finite `X ⊆ ℝ²` and any
`k`, there exist polynomials `ps₀, …, polys_{k−1}` (all nonzero) with
`deg(p i) ≤ 2^{⌊(i+1)/2⌋}` such that each of the `2^k` sign-pattern cells
contains at most `|X| / 2^k` points of `X`. -/

public alias CellDecomposition.polyCell_isOpen := main
public alias CellDecomposition.polyWall_isClosed := polyWall_isClosed
public alias CellDecomposition.polyWall_union_cells := polyWall_union_cells
public alias CellDecomposition.polyCell_pairwise_disjoint := polyCell_pairwise_disjoint
public alias CellDecomposition.polyCell_disjoint_wall := polyCell_disjoint_wall
public alias CellDecomposition.signPatternCell_snoc_true_subset := signPatternCell_snoc_true_subset
public alias CellDecomposition.signPatternCell_snoc_false_subset := signPatternCell_snoc_false_subset
public alias CellDecomposition.degree_bound_step := degree_bound_step
public alias CellDecomposition.card_fin_bool_fun := card_fin_bool_fun
public alias CellDecomposition.degree_sum_bound_even := degree_sum_bound_even
public alias CellDecomposition.degree_sum_bound := degree_sum_bound
public alias CellDecomposition.two_pow_log_bound := two_pow_log_bound
public alias CellDecomposition.two_pow_half_log_bound := two_pow_half_log_bound


-- created on 2026-10-23
-- updated on 2026-12-10
