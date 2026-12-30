module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.DifferentialAnalysis.code.DifferentialOperatorsFix
open MeasureTheory Distribution Set
open scoped SchwartzMap Topology
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[singSupp_compl_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/DifferentialOperatorsFix.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [MeasureSpace E]
  [BorelSpace E]
  {u : 𝓢'(E, ℂ)} :
-- imply
  (singSupp u)ᶜ = ⋃₀ {s : Set E | IsOpen s ∧ IsSmoothOn' u s} := by
-- proof
  simp [singSupp]


/--
[singSupp_compl_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/DifferentialOperatorsFix.lean)
-/
public abbrev Distribution.singSupp_compl_eq := @_root_.main



/--
[notMem_singSupp_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/DifferentialOperatorsFix.lean)
-/
@[path]
private lemma notMem_singSupp_iff_path
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [MeasureSpace E]
  [BorelSpace E]
  {u : 𝓢'(E, ℂ)}
  {x : E} :
-- imply
  x ∉ singSupp u ↔ ∃ s : Set E, IsOpen s ∧ IsSmoothOn' u s ∧ x ∈ s := by
-- proof
  simp [← mem_compl_iff, main, mem_sUnion, and_assoc]


-- created on 2026-10-23
-- updated on 2026-12-30