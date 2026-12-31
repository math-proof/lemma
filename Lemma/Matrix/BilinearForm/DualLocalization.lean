import Mathlib
import Initialize.Tactic.Attr.Basic
open LinearMap


/--
[dualSubmodule_span_localization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/BilinearForm/DualLocalization.lean)
-/
@[path]
private lemma dualSubmodule_span_localization
  [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V]
  {B : LinearMap.BilinForm K V}
  {S : Submonoid A}
  {M : Submodule A V}
-- given
  (hS : S ≤ nonZeroDivisors A)
  (hM : M.FG)
  {Aₛ : Type*} [CommRing Aₛ] [Algebra A Aₛ] [Module Aₛ V]
  [IsScalarTower A Aₛ V] [IsLocalization S Aₛ]
  [Algebra Aₛ K] [IsScalarTower A Aₛ K] [IsScalarTower Aₛ K V] :
-- imply
  B.dualSubmodule (Submodule.span Aₛ (M : Set V)) =
    Submodule.span Aₛ (B.dualSubmodule M : Set V) := by
-- proof
  sorry


-- created on 2026-10-20
-- updated on 2026-11-16
