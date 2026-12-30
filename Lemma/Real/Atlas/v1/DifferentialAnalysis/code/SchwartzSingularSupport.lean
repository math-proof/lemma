module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.DifferentialAnalysis.code.SchwartzSingularSupport
open MeasureTheory Set ConeSupport
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[schwartz_singularSupport_empty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/SchwartzSingularSupport.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {f : 𝓢(E n, ℂ)} :
-- imply
  singularSupport (schwEmbed f) = ∅ := by
-- proof
  apply ConeSupport.schwartz_singularSupport_empty f


-- created on 2026-10-23
-- updated on 2026-12-30