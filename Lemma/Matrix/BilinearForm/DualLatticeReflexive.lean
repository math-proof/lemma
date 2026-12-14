module
public import Lemma.Matrix.BilinearForm.DualLattice
open LinearMap (BilinForm)
open Module Matrix


public abbrev LinearMap.BilinForm.dualSubmodule_flip_dualSubmodule_of_isLattice
  [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K] [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V] [FiniteDimensional K V] [IsDomain A]
  {M : Submodule A V} [Submodule.IsLattice K M] [Module.IsReflexive A M]
  {B : BilinForm K V}
-- given
  (h : B.Nondegenerate) :
-- imply
  B.flip.dualSubmodule (B.dualSubmodule M) = M := by
-- proof
  apply le_antisymm
  ·
    intro x hx
    -- Identify `D(M)` with the module dual via the pairing.
    let e : (B.dualSubmodule M) ≃ₗ[A] Module.Dual A M :=
      LinearEquiv.ofBijective (B.dualSubmoduleToDual M)
        (LinearMap.BilinForm.dualSubmoduleToDual_bijective
          (B := B) (M := M) h Submodule.IsLattice.span_eq_top)
    -- The functional on `D(M)` cut out by `x` against `B.flip`.
    let φ : Module.Dual A (B.dualSubmodule M) :=
      B.flip.dualSubmoduleToDual (B.dualSubmodule M) ⟨x, hx⟩
    -- Transport it to the double dual and recover a lattice element by reflexivity.
    obtain ⟨m, hm⟩ :=
      (Module.bijective_dual_eval A M).2 (φ.comp e.symm.toLinearMap)
    have key : ∀ g : Module.Dual A M, φ (e.symm g) = g m := fun g => by
      have hgm := LinearMap.congr_fun hm g
      rwa [Module.Dual.eval_apply, LinearMap.comp_apply, eq_comm] at hgm
    -- It suffices to show `x = m`, comparing in the flip-double dual.
    have hspan₂ : Submodule.span K (B.dualSubmodule M : Set V) = ⊤ :=
      B.dualSubmodule_span_eq_top Submodule.IsLattice.fg
    have hinj := B.flip.dualSubmoduleToDual_injective h.flip
      (B.dualSubmodule M) hspan₂
    have hme : (m : V) ∈ B.flip.dualSubmodule (B.dualSubmodule M) :=
      (BilinForm.le_flip_dualSubmodule (B := B)).mpr le_rfl m.2
    have hfun : (B.flip.dualSubmoduleToDual (B.dualSubmodule M)) ⟨x, hx⟩ =
      (B.flip.dualSubmoduleToDual (B.dualSubmodule M)) ⟨(m : V), hme⟩ := by
      apply LinearMap.ext
      intro z
      have h1 : φ z = (e z) m := by
        have h := key (e z)
        rwa [LinearEquiv.symm_apply_apply] at h
      have h2 : (e z) m =
        B.flip.dualSubmodulePairing ⟨(m : V), hme⟩ z := by
        apply FaithfulSMul.algebraMap_injective A K
        change algebraMap A K (B.dualSubmodulePairing z m) = _
        rw [BilinForm.dualSubmodulePairing_spec, BilinForm.dualSubmodulePairing_spec,
          BilinForm.flip_apply]
      have h3 : ((B.flip.dualSubmoduleToDual (B.dualSubmodule M)) ⟨x, hx⟩) z =
        φ z := rfl
      have h4 : ((B.flip.dualSubmoduleToDual (B.dualSubmodule M)) ⟨(m : V), hme⟩) z =
        B.flip.dualSubmodulePairing ⟨(m : V), hme⟩ z := rfl
      rw [h3, h4, h1, h2]
    have hveq : x = (m : V) := congrArg Subtype.val (hinj hfun)
    simpa only [hveq] using m.2
  · exact (BilinForm.le_flip_dualSubmodule (B := B)).mpr le_rfl

public abbrev LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_isLattice
  [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K] [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V] [FiniteDimensional K V] [IsDedekindDomain A]
  {M : Submodule A V} [Submodule.IsLattice K M]
  {B : BilinForm K V}
-- given
  (h : B.Nondegenerate)
  (h₀ : B.IsSymm) :
-- imply
  B.dualSubmodule (B.dualSubmodule M) = M := by
-- proof
  have : Module.IsTorsionFree A V :=
    Module.IsTorsionFree.trans_faithfulSMul A K V
  have : Module.FinitePresentation A M :=
    Module.finitePresentation_of_finite A M
  have : Module.Projective A M :=
    Module.Flat.projective_of_finitePresentation
  have hflip : B.flip = B := BilinForm.isSymm_iff_flip.mp h₀
  have h := LinearMap.BilinForm.dualSubmodule_flip_dualSubmodule_of_isLattice
    (B := B) (M := M) h
  rwa [hflip] at h

/--
[LinearMap.BilinForm.dualSubmodule_flip_dualSubmodule_of_isLattice](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/BilinearForm/DualLatticeReflexive.lean)
-/
@[path]
private lemma main
  [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K] [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V] [FiniteDimensional K V] [IsDomain A]
  {M : Submodule A V} [Submodule.IsLattice K M] [Module.IsReflexive A M]
  {B : BilinForm K V}
-- given
  (h : B.Nondegenerate) :
-- imply
  B.flip.dualSubmodule (B.dualSubmodule M) = M :=
-- proof
  LinearMap.BilinForm.dualSubmodule_flip_dualSubmodule_of_isLattice (B := B) (M := M) h

/--
[LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_isLattice](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/BilinearForm/DualLatticeReflexive.lean)
-/
@[path]
private lemma dualSubmodule_dualSubmodule_of_isLattice_path
  [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K] [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V] [FiniteDimensional K V] [IsDedekindDomain A]
  {M : Submodule A V} [Submodule.IsLattice K M]
  {B : BilinForm K V}
-- given
  (h : B.Nondegenerate)
  (h₀ : B.IsSymm) :
-- imply
  B.dualSubmodule (B.dualSubmodule M) = M :=
-- proof
  LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_isLattice (B := B) (M := M) h h₀


-- created on 2026-10-20
-- updated on 2026-12-14
