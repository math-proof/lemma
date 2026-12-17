module
public import Structure.v1.Atlas.LieGroups.code.HighestWeightModules
open TriangularDecomposition


/--
[ChevalleyData.sl2_weight_integrality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/HighestWeightModules.lean)
-/
@[path]
private lemma main
  {R : Type u_1} {V : Type u_mod} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup V] [Module R V] [IsNoetherian R V] [Module.IsTorsionFree R V]
  {𝔤 : Type u_2} [LieRing 𝔤] [LieAlgebra R 𝔤] [LieRingModule 𝔤 V] [LieModule R 𝔤 V]
  {Δ : TriangularDecomposition R 𝔤} {c : ChevalleyData Δ} {i : Fin c.rank} {v : V} {μ : R}
-- given
  (h₀ : v ≠ 0)
  (h₁ : ⁅c.posGen i, v⁆ = 0)
  (h₂ : ⁅(c.simpleCoroot i : 𝔤), v⁆ = μ • v) :
-- imply
  ∃ n : ℕ, μ = (n : R) := by
-- proof
  if h₃ : (c.simpleCoroot i : 𝔤) = 0 then
    have hμv : μ • v = 0 := by rw [← h₂, h₃, zero_lie]
    refine ⟨0, ?_⟩
    simp only [Nat.cast_zero]
    by_contra hμ
    exact h₀ ((Module.IsTorsionFree.isSMulRegular (M := V)
      ⟨fun a b hab => mul_left_cancel₀ hμ hab,
        fun a b hab => mul_right_cancel₀ hμ hab⟩)
      (show μ • v = μ • 0 by simp [hμv]))
  else
    have t : IsSl2Triple (c.simpleCoroot i : 𝔤) (c.posGen i) (c.negGen i) :=
      IsSl2Triple.mk h₃
        (c.bracket_ef i)
        (by rw [two_nsmul]; exact c.bracket_he i)
        (by rw [two_nsmul]; exact c.bracket_hf i)
    exact (IsSl2Triple.HasPrimitiveVectorWith.mk (t := t) h₀ h₂ h₁).exists_nat

/--
[exercise_8_11](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/HighestWeightModules.lean)
-/
@[path]
private lemma exercise_8_11
  {R : Type u_1} {V : Type u_mod} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup V] [Module R V] [IsNoetherian R V] [Module.IsTorsionFree R V]
  {𝔤 : Type u_2} [LieRing 𝔤] [LieAlgebra R 𝔤] [LieRingModule 𝔤 V] [LieModule R 𝔤 V]
  {Δ : TriangularDecomposition R 𝔤} {c : ChevalleyData Δ} {w : Δ.𝔥 →ₗ[R] R} {i : Fin c.rank}
-- given
  (h₀ : IsHighestWeightModule Δ V w) :
-- imply
  ∃ n : ℕ, w (c.simpleCoroot i) = (n : R) := by
-- proof
  refine main h₀.hwv_ne_zero (h₀.npos_action ⟨c.posGen i, c.posGen_mem i⟩) ?_
  exact h₀.cartan_action (c.simpleCoroot i)


-- created on 2026-10-23
-- updated on 2026-12-17
