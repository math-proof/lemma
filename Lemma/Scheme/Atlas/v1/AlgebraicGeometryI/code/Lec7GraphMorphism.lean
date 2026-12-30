module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec7GraphMorphism
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[graphOfMorphism_eq_range](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec7GraphMorphism.lean)
-/
@[path]
private lemma main
  {f : X → Y} :
-- imply
  graphOfMorphism f = Set.range (fun x => (x, f x)) := by
-- proof
  ext ⟨x, y⟩
  simp only [graphOfMorphism, Set.mem_setOf_eq, Set.mem_range, Prod.mk.injEq]
  constructor
  · intro h; exact ⟨x, rfl, h.symm⟩
  · rintro ⟨a, rfl, rfl⟩; rfl


-- created on 2026-10-23
-- updated on 2026-12-30