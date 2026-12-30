module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.SumSquares.RepresentationCount
open SumSquares
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[mem_solutions](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
@[path]
private lemma main
  {k n : ℕ}
  {x : Fin k → ℤ} :
-- imply
  x ∈ solutions k n ↔ dotProduct x x = (n : ℤ) :=
-- proof
  Iff.rfl


/--
[mem_solutions](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
public abbrev SumSquares.mem_solutions := @_root_.main


/--
[solutions_finite](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
@[path]
private lemma solutions_finite_path
  (k n : ℕ) :
-- imply
  Set.Finite (solutions k n) := by
-- proof
  apply (Set.Finite.pi fun _ => Set.finite_Icc (-(n : ℤ)) (n : ℤ)).subset
  intro x hx
  rw [Set.mem_pi]
  intro i _
  rw [Set.mem_Icc]
  have hsq : x i ^ 2 ≤ (n : ℤ) := by
    rw [← (mem_solutions.mp hx)]
    simpa only [dotProduct, pow_two] using
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (x j))
        (Finset.mem_univ i)
  have habs : |x i| ≤ (n : ℤ) := by
    simpa only [Int.natCast_natAbs] using (Int.natAbs_le_self_sq (x i)).trans hsq
  exact abs_le.mp habs


/--
[solutions_finite](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
public abbrev SumSquares.solutions_finite := @_root_.solutions_finite_path


/--
[representationNumber_eq_toFinset_card](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
@[path]
private lemma representationNumber_eq_toFinset_card_path
  {k n : ℕ} :
-- imply
  representationNumber k n = (solutions_finite_path k n).toFinset.card :=
-- proof
Set.ncard_eq_toFinset_card _ _


/--
[representationNumber_eq_toFinset_card](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
public abbrev SumSquares.representationNumber_eq_toFinset_card := @_root_.representationNumber_eq_toFinset_card_path


/--
[zero_mem_solutions](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
@[path]
private lemma zero_mem_solutions_path
  {k : ℕ} :
-- imply
  (0 : Fin k → ℤ) ∈ solutions k 0 := by
-- proof
  simp [main, dotProduct]


/--
[zero_mem_solutions](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
public abbrev SumSquares.zero_mem_solutions := @_root_.zero_mem_solutions_path


/--
[zero_notMem_solutions_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
@[path]
private lemma zero_notMem_solutions_succ_path
  {k n : ℕ} :
-- imply
  (0 : Fin k → ℤ) ∉ solutions k (n + 1) := by
-- proof
  simp only [main]
  intro h
  have h0 : dotProduct (0 : Fin k → ℤ) (0 : Fin k → ℤ) = 0 := by
    simp [dotProduct]
  rw [h0] at h
  have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  exact hne h.symm


/--
[zero_notMem_solutions_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
public abbrev SumSquares.zero_notMem_solutions_succ := @_root_.zero_notMem_solutions_succ_path


/--
[neg_mem_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
@[path]
private lemma neg_mem_iff_path
  {k n : ℕ}
  {x : Fin k → ℤ} :
-- imply
  (-x) ∈ solutions k n ↔ x ∈ solutions k n := by
-- proof
  simp [main, neg_dotProduct, dotProduct_neg]


/--
[neg_mem_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
public abbrev SumSquares.neg_mem_iff := @_root_.neg_mem_iff_path


/--
[solutions_zero_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
@[path]
private lemma solutions_zero_zero_path
  :
-- imply
  solutions 0 0 = Set.univ := by
-- proof
  ext x
  simp [main, dotProduct]


/--
[solutions_zero_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
public abbrev SumSquares.solutions_zero_zero := @_root_.solutions_zero_zero_path


/--
[solutions_zero_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
@[path]
private lemma solutions_zero_succ_path
  {n : ℕ} :
-- imply
  solutions 0 (n + 1) = ∅ := by
-- proof
  ext x
  simp only [Set.mem_empty_iff_false, main, iff_false]
  intro h
  have h0 : dotProduct x x = 0 := by
    simp [dotProduct]
  have heq : ((n + 1 : ℕ) : ℤ) = 0 := by
    calc ((n + 1 : ℕ) : ℤ) = dotProduct x x := h.symm
      _ = 0 := h0
  have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  exact hne heq


/--
[solutions_zero_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
public abbrev SumSquares.solutions_zero_succ := @_root_.solutions_zero_succ_path


/--
[solutions_one_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
@[path]
private lemma solutions_one_zero_path
  :
-- imply
  solutions 1 0 = {(0 : Fin 1 → ℤ)} := by
-- proof
  ext x
  simp only [main, Set.mem_singleton_iff]
  have hDot : dotProduct x x = x (0 : Fin 1) * x 0 := by
    simp only [dotProduct]
    have hU : (Finset.univ : Finset (Fin 1)) = {(0 : Fin 1)} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    rw [hU, Finset.sum_singleton]
  rw [hDot]
  have hx : x = (0 : Fin 1 → ℤ) ↔ x (0 : Fin 1) = 0 := by
    constructor
    · intro h
      exact congr_fun h 0
    · intro h0
      funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      rw [hi, h0, Pi.zero_apply]
  rw [hx]
  simp [mul_eq_zero]


/--
[solutions_one_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
public abbrev SumSquares.solutions_one_zero := @_root_.solutions_one_zero_path


/--
[representationNumber_zero_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
@[path]
private lemma representationNumber_zero_zero_path
  :
-- imply
  representationNumber 0 0 = 1 := by
-- proof
  simp [representationNumber, solutions_zero_zero_path, Set.ncard_univ]


/--
[representationNumber_zero_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
public abbrev SumSquares.representationNumber_zero_zero := @_root_.representationNumber_zero_zero_path


/--
[representationNumber_zero_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
@[path]
private lemma representationNumber_zero_succ_path
  {n : ℕ} :
-- imply
  representationNumber 0 (n + 1) = 0 := by
-- proof
  simp [representationNumber, solutions_zero_succ_path]


/--
[representationNumber_zero_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
public abbrev SumSquares.representationNumber_zero_succ := @_root_.representationNumber_zero_succ_path


/--
[representationNumber_one_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SumSquares/RepresentationCount.lean)
-/
@[path]
private lemma representationNumber_one_zero_path
  :
-- imply
  representationNumber 1 0 = 1 := by
-- proof
  simp [representationNumber, solutions_one_zero_path]


-- created on 2026-10-20
-- updated on 2026-12-30