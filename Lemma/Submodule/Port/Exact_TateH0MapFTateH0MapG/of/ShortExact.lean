import Mathlib
import Initialize.Tactic.Attr.Basic
import Lemma.LinearMap.TateCohomology
open CategoryTheory Rep


/--
[Rep_exact_tateH0Map_tateH0Map](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Rep_exact_tateH0Map_tateH0Map.lean)
-/
@[path]
private lemma main
  [CommRing k] [Group G] [Fintype G]
  {X : ShortComplex (Rep k G)}
-- given
  (hX : X.ShortExact) :
-- imply
  Function.Exact (Rep.tateH0Map X.f) (Rep.tateH0Map X.g) := by
  classical
    have hfinj : Function.Injective X.f.hom := (Rep.mono_iff_injective X.f).1 hX.mono_f
    have hgsurj : Function.Surjective X.g.hom := (Rep.epi_iff_surjective X.g).1 hX.epi_g
    have hker : LinearMap.range X.f.hom.toLinearMap = LinearMap.ker X.g.hom.toLinearMap :=
      (hX.exact.map (forget₂ (Rep k G) (ModuleCat k))).moduleCat_range_eq_ker
    have hgf : ∀ a : X.X₁, X.g.hom (X.f.hom a) = 0 := fun a => by
      rw [← Rep.comp_apply, X.zero]; rfl
    have hnorminv : ∀ (g : G) (v : X.X₂), X.X₂.ρ g (X.X₂.ρ.norm v) = X.X₂.ρ.norm v := fun g v =>
      (Representation.mem_invariants X.X₂.ρ _).1 (X.X₂.ρ.norm_apply_mem_invariants v) g
    intro z
    constructor
    ·
      intro hz
      obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [Rep.tateH0Map_mk, Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨c, hc⟩ := hz
      obtain ⟨x₃, rfl⟩ := Representation.Coinvariants.mk_surjective _ c
      obtain ⟨b, hb⟩ := hgsurj x₃
      have hc' : X.X₃.ρ.norm x₃ = X.g.hom x₂ := by
-- proof
        have h := congrArg Subtype.val hc
        rwa [Representation.normBar_mk] at h
      have hk : ((x₂ : X.X₂) - X.X₂.ρ.norm b) ∈ LinearMap.ker X.g.hom.toLinearMap := by
        show X.g.hom ((x₂ : X.X₂) - X.X₂.ρ.norm b) = 0
        rw [map_sub, Rep.hom_norm_apply, hb, hc', sub_self]
      rw [← hker] at hk
      obtain ⟨a, ha⟩ := hk
      have ha' : X.f.hom a = (x₂ : X.X₂) - X.X₂.ρ.norm b := ha
      have hainv : a ∈ X.X₁.ρ.invariants := by
        rw [Representation.mem_invariants]
        intro g
        apply hfinj
        rw [Rep.hom_comm_apply, ha', map_sub, hnorminv, x₂.2 g]
      refine ⟨Submodule.Quotient.mk ⟨a, hainv⟩, ?_⟩
      rw [Rep.tateH0Map_mk]
      rw [Submodule.Quotient.eq]
      refine ⟨Representation.Coinvariants.mk _ (-b), ?_⟩
      apply Subtype.ext
      rw [Representation.normBar_mk, Representation.coe_normToInvariants_apply, map_neg]
      show -X.X₂.ρ.norm b = X.f.hom a - (x₂ : X.X₂)
      rw [ha']
      abel
    ·
      rintro ⟨w, rfl⟩
      obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [Rep.tateH0Map_mk, Rep.tateH0Map_mk, Submodule.Quotient.mk_eq_zero]
      refine ⟨0, ?_⟩
      apply Subtype.ext
      rw [map_zero]
      show (0 : X.X₃) = X.g.hom (X.f.hom x₁)
      rw [hgf]


-- created on 2026-10-23
-- updated on 2026-12-22
