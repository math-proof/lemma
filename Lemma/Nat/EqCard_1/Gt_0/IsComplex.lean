import Mathlib
import Initialize.Tactic.Attr.Basic


/--
[NumberField_InfinitePlace_natCard_units_completion_quotient_range_powMonoidHom_of_isComplex](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_NumberField_InfinitePlace_natCard_units_completion_quotient_range_powMonoidHom_of_isComplex.lean)
-/

private lemma  P2mS26ArchPowC.index_range_powMonoidHom_congr {G H : Type*} [CommGroup G] [CommGroup H] (φ : G ≃* H) (n : ℕ) :
    (powMonoidHom n : G →* G).range.index = (powMonoidHom n : H →* H).range.index := by
  rw [← Subgroup.index_map_of_bijective (f := φ.toMonoidHom) φ.bijective, ← MonoidHom.range_comp]
  have hc : φ.toMonoidHom.comp (powMonoidHom n) = (powMonoidHom n).comp φ.toMonoidHom := by
    ext x; simp
  rw [hc, MonoidHom.range_comp, MonoidHom.range_eq_top.2 φ.surjective, ← MonoidHom.range_eq_map]

private lemma  P2mS26ArchPowC.range_powMonoidHom_units_eq_top_of_isAlgClosed (F : Type*) [Field F] [IsAlgClosed F]
    {n : ℕ} (h₀ : n > 0) : (powMonoidHom n : Fˣ →* Fˣ).range = ⊤ := by
  rw [eq_top_iff]
  rintro u -
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : F) h₀
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow h₀.ne'] at hz
    exact u.ne_zero hz.symm
  refine ⟨Units.mk0 z hz0, ?_⟩
  ext
  simp [hz]
@[path]
private lemma main
  [Field K]
  {w : NumberField.InfinitePlace K}
  {n : ℕ}
-- given
  (h₁ : w.IsComplex)
  (h₀ : n > 0) :
-- imply
  Nat.card ((w.Completion)ˣ ⧸ (powMonoidHom n : (w.Completion)ˣ →* (w.Completion)ˣ).range) = 1 := by
-- proof
  rw [← Subgroup.index_eq_card,
    P2mS26ArchPowC.index_range_powMonoidHom_congr
      (Units.mapEquiv (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex h₁).toMulEquiv) n,
    P2mS26ArchPowC.range_powMonoidHom_units_eq_top_of_isAlgClosed ℂ h₀, Subgroup.index_top]


-- created on 2026-10-05
-- updated on 2026-12-31
