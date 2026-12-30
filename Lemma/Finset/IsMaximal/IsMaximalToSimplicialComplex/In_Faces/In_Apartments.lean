import Structure.v1.Atlas.Buildings.code.Building.AptIsCoxeterProof
open ChamberComplex


/--
[building_max_in_apt_is_apt_max](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/ThicknessAptStructureProof.lean)
-/
@[path]
private lemma main
  [DecidableEq V]
  {K : ChamberComplex V}
  {p : AptIsCoxeterProof.PreApartmentData K}
  {A : SimplicialComplex V}
  {C : Finset V}
-- given
  (h_A : A ∈ p.apartments)
  (h_C_A : C ∈ A.faces)
  (h_C_K : K.toSimplicialComplex.IsMaximal C) :
-- imply
  A.IsMaximal C :=
-- proof
  p.building_maximal_in_apt_is_apt_maximal A h_A C h_C_A h_C_K


-- created on 2026-10-24
