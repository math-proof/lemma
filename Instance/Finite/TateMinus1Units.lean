module
public import Def.v1.Atlas.NumberTheoryI.code.ArtinUnramified.Part12
@[expose] public section


namespace ArtinUnramified

section

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] [FiniteDimensional K L]

open NumberField in
instance tateMinus1Units.finite [Fintype (L ≃ₐ[K] L)] [IsCyclic (L ≃ₐ[K] L)] :
    Finite (tateMinus1Units K L) := by
  classical

  set n := Fintype.card (L ≃ₐ[K] L) with hn_def
  have hn_ne : n ≠ 0 := Fintype.card_ne_zero

  haveI : Group.FG (𝓞 L)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  haveI : Group.FG ↥(normKerUnits K L) :=
    (Group.fg_iff_subgroup_fg _).mpr (subgroup_fg_of_comm_fg (L := L) _)

  haveI hpow : (powMonoidHom (α := ↥(normKerUnits K L)) n).range.FiniteIndex :=
    Subgroup.finiteIndex_range_powMonoidHom_of_fg _ hn_ne


  have hle : (powMonoidHom (α := ↥(normKerUnits K L)) n).range ≤
      (augmentationUnitsSubgroup K L).subgroupOf (normKerUnits K L) := by
    intro ⟨v, hv_mem⟩ hv_range
    rw [MonoidHom.mem_range] at hv_range
    obtain ⟨⟨w, hw_mem⟩, hw_eq⟩ := hv_range
    simp only [Subgroup.mem_subgroupOf]
    have hv_eq : v = w ^ n := by
      have := congr_arg Subtype.val hw_eq
      simpa [SubgroupClass.coe_pow, powMonoidHom_apply] using this.symm
    rw [hv_eq]
    have hw_ker : normMapUnits K L w = 1 := by
      have := hw_mem
      rwa [normKerUnits, MonoidHom.mem_ker] at this
    exact pow_card_mem_augmentationUnitsSubgroup K L w hw_ker

  haveI : ((augmentationUnitsSubgroup K L).subgroupOf (normKerUnits K L)).FiniteIndex :=
    Subgroup.finiteIndex_of_le hle
  exact Subgroup.finite_quotient_of_finiteIndex

end

end ArtinUnramified
