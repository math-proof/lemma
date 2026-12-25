module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.Buildings.code.Building.Basic.Part2
public import Lemma.Finset.Any_AndAllS_ImpIsMaximal.IsMaximal.In_Faces.In_Apartments
public import Lemma.Set.ApartmentsToApartmentSystem.eq.Apartments.of.IsThick
public import Lemma.Nat.NotChamberAdjacent
public import Def.v1.Atlas.Buildings.code.Building.AptIsCoxeterProof
public import Def.v1.Atlas.Buildings.code.ChamberComplex.CoxeterComplex.Part2
open Set
open Nat (NotChamberAdjacent)
open scoped Classical


/--
[thin_unique_other_chamber](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/UniqueLabellingHelper.lean)
-/
@[path]
private lemma main
  [DecidableEq V]
  {K : ChamberComplex V}
  {F C : Finset V}
-- given
  (h_thin : K.IsThin)
  (h_FC : K.toSimplicialComplex.IsFacet F C)
  (h_C : K.toSimplicialComplex.IsMaximal C) :
-- imply
  ∃! D, D ≠ C ∧ K.toSimplicialComplex.IsFacet F D ∧ K.toSimplicialComplex.IsMaximal D :=
-- proof
  h_thin F C h_FC h_C
-- In a Coxeter complex, a strictly monotone labelling on faces has
-- $|\text{lab}(s)| = |s|$ for every face $s$.


-- created on 2026-10-24
-- updated on 2026-12-12
