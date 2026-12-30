module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.AlgebraicTopologyI.code.Section6
open Finset BigOperators AlgebraicTopologyI
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[faceMap_mem_stdSimplex](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section6.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {i : Fin (n + 2)}
  {t : Fin (n + 1) → ℝ}
-- given
  (ht : t ∈ stdSimplex ℝ (Fin (n + 1))) :
-- imply
  Fin.insertNth i (0 : ℝ) t ∈ stdSimplex ℝ (Fin (n + 2)) := by
-- proof
  apply AlgebraicTopologyI.faceMap_mem_stdSimplex n i t ht


-- created on 2026-10-23
-- updated on 2026-12-30