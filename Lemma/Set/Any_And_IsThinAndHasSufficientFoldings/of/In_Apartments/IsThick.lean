module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.Building.AptIsCoxeterUnconditional
public import Theorem.v1.Atlas.Buildings.code.Building.ThicknessHypAssembly
open ChamberComplex AptIsCoxeterProof
public section


/--
[apt_sufficient_foldings](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/AptSufficientFoldings.lean)
-/
@[path]
private lemma main
  {V : Type}
  [DecidableEq V]
  {K : ChamberComplex V}
  {pre : PreApartmentData K}
  {A : SimplicialComplex V}
-- given
  (hThick : K.IsThick)
  (hA : A ∈ pre.apartments) :
-- imply
  ∃ (cc : ChamberComplex V), cc.toSimplicialComplex = A ∧ cc.IsThin ∧ HasSufficientFoldings cc :=
-- proof
  thickness_hyp K hThick pre A hA


-- created on 2026-10-23
-- updated on 2026-11-30
