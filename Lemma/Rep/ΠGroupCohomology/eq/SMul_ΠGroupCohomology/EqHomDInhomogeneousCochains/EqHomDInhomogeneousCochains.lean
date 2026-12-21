import Mathlib
import Initialize.Tactic.Attr.Basic
open CategoryTheory groupCohomology


/--
[groupCohomology_pi_cocyclesMk_zsmul](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_groupCohomology_pi_cocyclesMk_zsmul.lean)
-/
@[path]
private lemma main
  [Group G]
  {A : Rep.{0} ℤ G}
  {n : ℕ}
  {m : ℤ}
  {x : (Fin n → G) → A}
-- given
  (h_x : (inhomogeneousCochains.d A n).hom x = 0)
  (h_mx : (inhomogeneousCochains.d A n).hom (m • x) = 0) :
-- imply
  groupCohomology.π A n (groupCohomology.cocyclesMk (m • x) h_mx) = m • groupCohomology.π A n (groupCohomology.cocyclesMk x h_x) := by
-- proof
  have h : groupCohomology.cocyclesMk (m • x) h_mx = m • groupCohomology.cocyclesMk x h_x := by
    apply (ModuleCat.mono_iff_injective (iCocycles A n)).1 inferInstance
    rw [map_zsmul, iCocycles_mk, iCocycles_mk]
  rw [h, map_zsmul]


-- created on 2026-10-03
