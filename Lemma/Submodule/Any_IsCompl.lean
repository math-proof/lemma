import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.AlgebraNotes.code.RepresentationTheory


/--
[maschke_complement](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/RepresentationTheory.lean)
-/
@[path]
private lemma main
  [Field k]
  [Group G]
  [Finite G]
  [NeZero (Nat.card G : k)]
  [AddCommGroup V]
  [Module (MonoidAlgebra k G) V]
  {p : Submodule (MonoidAlgebra k G) V} :
-- imply
  ∃ q : Submodule (MonoidAlgebra k G) V, IsCompl p q :=
-- proof
  MonoidAlgebra.Submodule.exists_isCompl p

/--
[maschke_semisimple](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/RepresentationTheory.lean)
-/
@[path]
private lemma maschke_semisimple
  [Field k]
  [Group G]
  [Finite G]
  [NeZero (Nat.card G : k)]
  [AddCommGroup V]
  [Module k V]
  {ρ : Representation k G V} :
-- imply
  ρ.IsSemisimpleRepresentation :=
-- proof
  inferInstance

/--
[maschke_semisimple_complex](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/RepresentationTheory.lean)
-/
@[path]
private lemma maschke_semisimple_complex
  [Group G]
  [Finite G]
  [AddCommGroup V]
  [Module ℂ V]
  {ρ : Representation ℂ G V} :
-- imply
  ρ.IsSemisimpleRepresentation := by
-- proof
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  exact maschke_semisimple


-- created on 2026-10-23
