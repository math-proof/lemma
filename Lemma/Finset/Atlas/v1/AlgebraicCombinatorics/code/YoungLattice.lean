module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.v1.Atlas.AlgebraicCombinatorics.code.YoungLattice.Part3
open SpernerProperty YoungLattice YoungLattice.Lmn
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[complement_complement](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma main
  {m n : ℕ}
  {p : Lmn m n} :
-- imply
  p.complement.complement = p := by
-- proof
  apply ext; intro i
  show (complement (complement p)).val i = p.val i
  simp only [complement, Fin.rev_rev]
  apply Fin.ext; simp only []
  have := (p.val i).isLt; omega


/--
[complement_complement](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev YoungLattice.Lmn.complement_complement := @_root_.main


/--
[complement_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma complement_injective_path
  {m n : ℕ} :
-- imply
  Function.Injective (complement (m := m) (n := n)) := by
-- proof
  intro p q h
  have := congr_arg complement h
  rwa [main, main] at this


/--
[complement_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev YoungLattice.Lmn.complement_injective := @_root_.complement_injective_path


/--
[grade_complement](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma grade_complement_path
  {m n : ℕ}
  {p : Lmn m n} :
-- imply
  grade ℕ p.complement = m * n - grade ℕ p := by
-- proof
  rw [grade_eq, grade_eq]; have := sumParts_complement_add p; omega


/--
[grade_complement](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev YoungLattice.Lmn.grade_complement := @_root_.grade_complement_path


/--
[Lmn_isRankSymmetric](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma Lmn_isRankSymmetric_path
  {m n : ℕ} :
-- imply
  IsRankSymmetric (α := Lmn m n) := by
-- proof
  intro i hi
  have hrank : GradedPoset.rank (α := Lmn m n) = m * n := rfl
  rw [hrank] at hi ⊢
  unfold rankCount
  apply Finset.card_nbij complement
  ·
    intro p hp
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ,
      true_and] at hp ⊢
    rw [grade_complement_path, hp]
  ·
    intro p _ q _ h
    exact complement_injective_path h
  ·
    intro q hq
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ,
      true_and, Set.mem_image] at hq ⊢
    refine ⟨q.complement, ?_, main q⟩
    rw [grade_complement_path]
    have h_le := grade_le_mul q
    omega


/--
[Lmn_isRankSymmetric](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev YoungLattice.Lmn.Lmn_isRankSymmetric := @_root_.Lmn_isRankSymmetric_path


/--
[ext](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma ext_eq_path
  {m n : ℕ}
  {p q : Lmn m n}
-- given
  (h : ∀ i, p.val i = q.val i) :
-- imply
  p = q := by
-- proof
  apply YoungLattice.Lmn.ext h


/--
[ext](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev ext_eq := @_root_.ext_eq_path

/--
[zero_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma zero_le_eq_path
  {m n : ℕ}
  {p : Lmn m n} :
-- imply
  zero m n ≤ p := by
-- proof
  apply YoungLattice.Lmn.zero_le p


/--
[zero_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev zero_le_eq := @_root_.zero_le_eq_path

/--
[sumParts_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma sumParts_zero_eq_path
  {m n : ℕ} :
-- imply
  sumParts (zero m n) = 0 := by
-- proof
  apply YoungLattice.Lmn.sumParts_zero


/--
[sumParts_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev sumParts_zero_eq := @_root_.sumParts_zero_eq_path

/--
[sumParts_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma sumParts_top_eq_path
  {m n : ℕ} :
-- imply
  sumParts (top m n) = m * n := by
-- proof
  apply YoungLattice.Lmn.sumParts_top


/--
[sumParts_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev sumParts_top_eq := @_root_.sumParts_top_eq_path

/--
[isMin_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma isMin_iff_eq_path
  {m n : ℕ}
  {p : Lmn m n} :
-- imply
  IsMin p ↔ p = zero m n := by
-- proof
  apply YoungLattice.Lmn.isMin_iff


/--
[isMin_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev isMin_iff_eq := @_root_.isMin_iff_eq_path

/--
[sumParts_strictMono](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma sumParts_strictMono_eq_path
  {m n : ℕ} :
-- imply
  StrictMono (sumParts (m := m) (n := n)) := by
-- proof
  apply YoungLattice.Lmn.sumParts_strictMono


/--
[sumParts_strictMono](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev sumParts_strictMono_eq := @_root_.sumParts_strictMono_eq_path

/--
[exists_between](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma exists_between_eq_path
  {m n : ℕ}
  {p q : Lmn m n}
-- given
  (hle : ∀ i, p.val i ≤ q.val i)
  (hne : p ≠ q)
  (hge2 : sumParts q ≥ sumParts p + 2) :
-- imply
  ∃ r : Lmn m n, p ≤ r ∧ r < q ∧ p ≠ r := by
-- proof
  apply YoungLattice.Lmn.exists_between hle hne hge2


/--
[exists_between](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev exists_between_eq := @_root_.exists_between_eq_path

/--
[covBy_sumParts](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma covBy_sumParts_eq_path
  {m n : ℕ}
  {p q : Lmn m n}
-- given
  (h : p ⋖ q) :
-- imply
  sumParts p ⋖ sumParts q := by
-- proof
  apply YoungLattice.Lmn.covBy_sumParts h


/--
[covBy_sumParts](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev covBy_sumParts_eq := @_root_.covBy_sumParts_eq_path

/--
[isMin_sumParts](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma isMin_sumParts_eq_path
  {m n : ℕ}
  {p : Lmn m n}
-- given
  (h : IsMin p) :
-- imply
  IsMin (sumParts p) := by
-- proof
  apply YoungLattice.Lmn.isMin_sumParts h


/--
[isMin_sumParts](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev isMin_sumParts_eq := @_root_.isMin_sumParts_eq_path

/--
[grade_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma grade_eq_eq_path
  {m n : ℕ}
  {p : Lmn m n} :
-- imply
  grade ℕ p = sumParts p := by
-- proof
  apply YoungLattice.Lmn.grade_eq p


/--
[grade_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev grade_eq_eq := @_root_.grade_eq_eq_path

/--
[sumParts_complement_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma sumParts_complement_add_eq_path
  {m n : ℕ}
  {p : Lmn m n} :
-- imply
  sumParts p.complement + sumParts p = m * n := by
-- proof
  apply YoungLattice.Lmn.sumParts_complement_add p


/--
[sumParts_complement_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
public abbrev sumParts_complement_add_eq := @_root_.sumParts_complement_add_eq_path

/--
[grade_le_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicCombinatorics/code/YoungLattice.lean)
-/
@[path]
private lemma grade_le_mul_eq_path
  {m n : ℕ}
  {p : Lmn m n} :
-- imply
  grade ℕ p ≤ m * n := by
-- proof
  apply YoungLattice.Lmn.grade_le_mul p


-- created on 2026-10-23
-- updated on 2026-12-30