module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[monotone_increasing_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/Monotone.lean)
-/
@[path]
private lemma main
  {x : ℕ → ℝ} :
-- imply
  Monotone x ↔ ∀ n : ℕ, x n ≤ x (n + 1) := by
-- proof
  constructor
  · intro hm n
    exact hm (Nat.le_succ n)
  · exact monotone_nat_of_le_succ


/--
[monotone_increasing_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/Monotone.lean)
-/
public abbrev Sequences.monotone_increasing_iff := @_root_.main



/--
[monotone_decreasing_convergence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/Monotone.lean)
-/
@[path]
private lemma monotone_decreasing_convergence_path
  {x : ℕ → ℝ}
-- given
  (hm : Antitone x) :
-- imply
  ((∃ L, Filter.Tendsto x Filter.atTop (nhds L)) ↔ BddBelow (Set.range x)) ∧ (BddBelow (Set.range x) → Filter.Tendsto x Filter.atTop (nhds (⨅ n, x n))) := by
-- proof
  constructor
  · constructor
    · rintro ⟨L, hL⟩
      exact hL.bddBelow_range
    · intro hb
      exact ⟨⨅ n, x n, tendsto_atTop_ciInf hm hb⟩
  · exact tendsto_atTop_ciInf hm


-- created on 2026-10-23
-- updated on 2026-12-30