module
public import Initialize.Tactic.Attr.Basic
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

private lemma SimplicialComplex.mem_chambers_iff
  [DecidableEq V]
  {K : SimplicialComplex V}
  {C : Finset V} :
-- imply
  C ∈ K.chambers ↔ K.IsMaximal C :=
-- proof
  Iff.rfl

private lemma SimplicialComplex.chambers_subset_faces
  [DecidableEq V]
  {K : SimplicialComplex V} :
-- imply
  K.chambers ⊆ K.faces := by
-- proof
  intro C hC
  exact (K.mem_chambers_iff.mp hC).1

private lemma Building.IsSpherical.finite_chambers
  [DecidableEq V]
  {b : Building V}
  {A : SimplicialComplex V}
-- given
  (h : b.IsSpherical)
  (hA : A ∈ b.apartmentSystem.apartments) :
-- imply
  Set.Finite A.chambers := by
-- proof
  apply Set.Finite.subset (h A hA)
  exact A.chambers_subset_faces


-- created on 2026-10-24
-- updated on 2026-12-13
