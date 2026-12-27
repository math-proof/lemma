module
public import Def.v1.Atlas.Buildings.code.Building.Spherical


/--
[areOpposite_symm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/Spherical.lean)
-/
@[path]
private lemma main
  [DecidableEq V]
  {K : SimplicialComplex V}
  {C D : Finset V}
-- given
  (h : AreOpposite K C D) :
-- imply
  AreOpposite K D C := by
-- proof
  obtain ⟨hC, hD, hmax⟩ := h
  refine ⟨hD, hC, fun C' D' hC' hD' => ?_⟩
  rw [Finset.Adjacent.galleryDist_comm (K := K) (C := D) (D := C)]
  exact hmax C' D' hC' hD'

private lemma Building.IsSpherical.finite_chambers
  [DecidableEq V]
  {b : Building V}
  {A : SimplicialComplex V}
-- given
  (h : b.IsSpherical)
  (h_A : A ∈ b.apartmentSystem.apartments) :
-- imply
  Set.Finite A.chambers := by
-- proof
  apply Set.Finite.subset (h A h_A)
  intro C hC
  exact hC.1


-- created on 2026-10-24
-- updated on 2026-12-27
