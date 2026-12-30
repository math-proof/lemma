module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.RealAnalysis.code.Sequences.Subsequences
open Sequences
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[bolzano_weierstrass](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/Subsequences.lean)
-/
@[path]
private lemma main
  {x : ℕ → ℝ}
-- given
  (hb : Bornology.IsBounded (Set.range x)) :
-- imply
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L, Filter.Tendsto (x ∘ φ) Filter.atTop (nhds L) := by
-- proof
  obtain ⟨a, _, φ, hφ, ha⟩ := tendsto_subseq_of_bounded hb (fun n => Set.mem_range_self n)
  exact ⟨φ, hφ, a, ha⟩


/--
[bolzano_weierstrass](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/Subsequences.lean)
-/
public abbrev Sequences.bolzano_weierstrass := @_root_.main



/--
[subseq_tendsto](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/Subsequences.lean)
-/
@[path]
private lemma subseq_tendsto_path
  {x : ℕ → ℝ}
  {L : ℝ}
  {φ : ℕ → ℕ}
-- given
  (hφ : StrictMono φ)
  (hx : Filter.Tendsto x Filter.atTop (nhds L)) :
-- imply
  Filter.Tendsto (x ∘ φ) Filter.atTop (nhds L) :=
-- proof
  hx.comp hφ.tendsto_atTop


-- created on 2026-10-23
-- updated on 2026-12-30