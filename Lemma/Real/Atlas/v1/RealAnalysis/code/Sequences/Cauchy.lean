module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[cauchy_seq_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/Cauchy.lean)
-/
@[path]
private lemma main
  {x : ℕ → ℝ} :
-- imply
  CauchySeq x ↔ ∀ ε > 0, ∃ M : ℕ, ∀ n k, n ≥ M → k ≥ M → |x n - x k| < ε := by
-- proof
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n k hn hk => by rw [← Real.dist_eq]; exact hN n hn k hk⟩
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    exact ⟨M, fun m hm n hn => by rw [Real.dist_eq]; exact hM m n hm hn⟩


/--
[cauchy_seq_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/Cauchy.lean)
-/
public abbrev Real_Analysis.cauchy_seq_iff := @_root_.main



/--
[cauchy_iff_convergent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/Cauchy.lean)
-/
@[path]
private lemma cauchy_iff_convergent_path
  {x : ℕ → ℝ} :
-- imply
  CauchySeq x ↔ ∃ L : ℝ, Filter.Tendsto x Filter.atTop (nhds L) := by
-- proof
  constructor
  · exact cauchySeq_tendsto_of_complete
  · rintro ⟨L, hL⟩
    exact hL.cauchySeq


-- created on 2026-10-23
-- updated on 2026-12-30