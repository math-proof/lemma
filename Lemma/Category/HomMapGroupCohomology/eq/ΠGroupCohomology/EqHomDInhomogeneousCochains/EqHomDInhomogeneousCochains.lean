import Mathlib
import Initialize.Tactic.Attr.Basic
open CategoryTheory groupCohomology


/--
[groupCohomology_map_pi_cocyclesMk_apply](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_groupCohomology_map_pi_cocyclesMk_apply.lean)
-/
@[path]
private lemma main
  [CommRing k] [Group G] [Group H]
  {A : Rep.{0} k H}
  {B : Rep.{0} k G}
  {f : G →* H}
  {φ : Rep.res f A ⟶ B}
  {n : ℕ}
  {x : (Fin n → H) → A}
-- given
  (h₀ : (inhomogeneousCochains.d A n).hom x = 0)
  (h₁ : (inhomogeneousCochains.d B n).hom (fun g => φ.hom (x (f ∘ g))) = 0) :
-- imply
  (groupCohomology.map f φ n).hom (groupCohomology.π A n (groupCohomology.cocyclesMk x h₀)) =
      groupCohomology.π B n (groupCohomology.cocyclesMk (fun g => φ.hom (x (f ∘ g))) h₁) := by
-- proof
  rw [groupCohomology.π_map_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective (iCocycles B n)).mp inferInstance
  rw [iCocycles_mk]
  have h1 : (cocyclesMap f φ n ≫ iCocycles B n) (cocyclesMk x h₀) = ((iCocycles A n) ≫ (cochainsMap f φ).f n) (cocyclesMk x h₀) := by
    rw [HomologicalComplex.cyclesMap_i]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, iCocycles_mk] at h1
  rw [h1, cochainsMap_f]
  rfl


-- created on 2026-10-05
-- updated on 2026-12-20
