module
public import Def.v1.Atlas.NumberTheoryI.code.ArtinUnramified.Part12
@[expose] public section


namespace ArtinUnramified

section

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [FiniteDimensional K L]

open NumberField in
instance tateH0Units.finite [Fintype (L ≃ₐ[K] L)] [IsCyclic (L ≃ₐ[K] L)] :
    Finite (tateH0Units K L) := by
  classical


  set n := Fintype.card (L ≃ₐ[K] L) with hn_def
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn_pos

  haveI : Group.FG (𝓞 L)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  haveI : Group.FG (unitsFixed K L) := by
    rw [Group.fg_iff_monoid_fg] at *
    have hfgA : AddGroup.FG (Additive (𝓞 L)ˣ) := by
      rw [AddGroup.fg_iff_addMonoid_fg]; exact Monoid.fg_iff_add_fg.mp ‹_›
    have hfgAH : AddGroup.FG (Additive ↥(unitsFixed K L)) := by
      rw [← Module.Finite.iff_addGroup_fg] at *
      exact Module.Finite.of_injective
        ((unitsFixed K L).toAddSubgroup.toIntSubmodule.subtype) Subtype.val_injective
    rw [Monoid.fg_iff_add_fg]; exact AddGroup.fg_iff_addMonoid_fg.mp hfgAH

  have hfin : (powMonoidHom (α := ↥(unitsFixed K L)) n).range.FiniteIndex :=
    Subgroup.finiteIndex_range_powMonoidHom_of_fg (unitsFixed K L) hn_ne


  have hle : (powMonoidHom (α := ↥(unitsFixed K L)) n).range ≤
      (normImageUnitsSubgroup K L).subgroupOf (unitsFixed K L) := by
    intro u hmem
    rw [MonoidHom.mem_range] at hmem
    obtain ⟨v, heq⟩ := hmem
    simp only [Subgroup.mem_subgroupOf]


    have hfixed : ∀ σ : (L ≃ₐ[K] L), σ • (v : (𝓞 L)ˣ) = (v : (𝓞 L)ˣ) := fun σ =>
      v.property σ

    have hnorm : normMapUnits K L (v : (𝓞 L)ˣ) = (v : (𝓞 L)ˣ) ^ n := by
      show ∏ σ : (L ≃ₐ[K] L), σ • (v : (𝓞 L)ˣ) = (v : (𝓞 L)ˣ) ^ n
      simp_rw [hfixed]
      rw [Finset.prod_const, Finset.card_univ, hn_def]

    have hval : (u : (𝓞 L)ˣ) = (v : (𝓞 L)ˣ) ^ n := by
      have := congr_arg Subtype.val heq
      simp [powMonoidHom_apply] at this
      exact this.symm
    rw [show (u : (𝓞 L)ˣ) = normMapUnits K L (v : (𝓞 L)ˣ) from by rw [hnorm, ← hval]]
    exact MonoidHom.mem_range.mpr ⟨(v : (𝓞 L)ˣ), rfl⟩

  haveI : ((normImageUnitsSubgroup K L).subgroupOf (unitsFixed K L)).FiniteIndex :=
    Subgroup.finiteIndex_of_le hle
  exact Subgroup.finite_quotient_of_finiteIndex

end

end ArtinUnramified
