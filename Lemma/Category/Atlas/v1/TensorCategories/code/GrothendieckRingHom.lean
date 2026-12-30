module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.TensorCategories.code.GrothendieckRing.Part2
open FusionRing


/--
[Proposition_1_16_2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRingHom.lean)
-/
@[path]
private lemma main
  [DecidableEq ι]
  [Fintype ι]
  [DecidableEq κ]
  [Fintype κ]
  {R : FusionRing ι}
  {S : FusionRing κ}
  {φ : FusionRingHom R S} :
-- imply
  ∃ f : GrRingOf R →+* GrRingOf S, ∀ a, (f a).coeff = φ.grMap a.coeff :=
-- proof
  ⟨φ.inducedRingHom, fun _ => rfl⟩


-- created on 2026-10-23
-- updated on 2026-12-29
