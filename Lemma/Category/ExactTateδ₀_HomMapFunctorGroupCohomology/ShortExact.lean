import Initialize.Tactic.Attr.Basic
import Lemma.Category.TateSeam
open CategoryTheory Rep


/--
[Rep_exact_tateDelta0_map](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Rep_exact_tateDelta0_map.lean)
-/
@[path]
private lemma main
  {k G : Type u} [CommRing k] [Group G] [Fintype G]
  {X : ShortComplex (Rep.{u} k G)}
-- given
  (h₀ : X.ShortExact) :
-- imply
  Function.Exact (Rep.tateδ₀ h₀) ((groupCohomology.functor k G 1).map X.f).hom := by
-- proof
  have h1 : LinearMap.range (groupCohomology.δ h₀ 0 1 rfl).hom =
      LinearMap.ker (groupCohomology.map (MonoidHom.id G) X.f 1).hom :=
    (groupCohomology.mapShortComplex₁_exact h₀ (rfl : 0 + 1 = 1)).moduleCat_range_eq_ker
  intro x
  change (groupCohomology.map (MonoidHom.id G) X.f 1).hom x = 0 ↔ _
  rw [← LinearMap.mem_ker, ← h1]
  constructor
  ·
    rintro ⟨w, rfl⟩
    refine ⟨Submodule.Quotient.mk ((groupCohomology.H0Iso X.X₃).hom w), ?_⟩
    rw [Rep.tateδ₀_mk]
    congr 1
    exact CategoryTheory.Iso.hom_inv_id_apply _ _
  ·
    rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨(groupCohomology.H0Iso X.X₃).inv z, (Rep.tateδ₀_mk h₀ z).symm⟩


-- created on 2026-10-24
-- updated on 2026-12-31
