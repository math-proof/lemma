module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.v1.Atlas.Buildings.code.Reflection.FiniteReflectionGroups.Defs.Part4
open Set FiniteReflectionGroups
open scoped InnerProductSpace
public section


@[path]
private lemma main
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {α v : E} :
-- imply
  linearReflectionLM α v = linearReflection α v := by
-- proof
  rfl


-- created on 2026-10-23
-- updated on 2026-11-29
