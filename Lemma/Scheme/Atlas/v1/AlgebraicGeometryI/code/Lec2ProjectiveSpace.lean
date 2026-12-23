module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec2ProjectiveSpace
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Formalization


/--
[ProjectiveSpace.π_eq_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec2ProjectiveSpace.lean)
-/
@[path]
private lemma main
  [Field k]
  {n : ℕ}
  {v w : PuncturedAffineSpace k n} :
-- imply
  ProjectiveSpace.π k n v = ProjectiveSpace.π k n w ↔ ∃ a : kˣ, a • (w : Fin (n + 1) → k) = (v : Fin (n + 1) → k) := by
-- proof
  simp only [ProjectiveSpace.π, Projectivization.mk'_eq_mk]
  exact Projectivization.mk_eq_mk_iff k _ _ v.2 w.2

/--
[ProjectiveSpace.π_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec2ProjectiveSpace.lean)
-/
@[path]
private lemma pi_surjective_path
  [Field k]
  {n : ℕ} :
-- imply
  Function.Surjective (ProjectiveSpace.π k n) := by
-- proof
  intro p
  induction p using Projectivization.ind with
  | h v hv => exact ⟨⟨v, hv⟩, rfl⟩

/--
[ProjectiveSpace.π_eq_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec2ProjectiveSpace.lean)
-/
public abbrev Formalization.ProjectiveSpace.π_eq_iff
  [Field k]
  {n : ℕ}
  {v w : PuncturedAffineSpace k n} :
  ProjectiveSpace.π k n v = ProjectiveSpace.π k n w ↔ ∃ a : kˣ, a • (w : Fin (n + 1) → k) = (v : Fin (n + 1) → k) :=
  main (k := k) (n := n) (v := v) (w := w)

/--
[ProjectiveSpace.π_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec2ProjectiveSpace.lean)
-/
public abbrev Formalization.ProjectiveSpace.π_surjective
  [Field k]
  {n : ℕ} :
  Function.Surjective (ProjectiveSpace.π k n) :=
  pi_surjective_path (k := k) (n := n)


-- created on 2026-10-23
-- updated on 2026-12-23
