module
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Buildings.code.BNPair.CellInvProof
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[BNPair.cell_inv_from_bnpair](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/CellInvProof.lean)
-/
@[path]
private lemma main
  [Group G]
  {M : CoxeterMatrix B_idx}
  {b : BNPair G M}
  {w : M.Group}
  {g : G}
-- given
  (h : g ∈ b.bruhatCell w) :
-- imply
  g⁻¹ ∈ b.bruhatCell w⁻¹ := by
-- proof
  apply b.cell_inv_from_bnpair w g h

/--
[BNPair.cell_inv_from_bnpair](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/CellInvProof.lean)
-/
public abbrev cell_inv_from_bnpair_eq
  [Group G]
  {M : CoxeterMatrix B_idx}
  {bp : BNPair G M}
  {w : M.Group}
  {g : G}
  (hg : g ∈ bp.bruhatCell w) :
  g⁻¹ ∈ bp.bruhatCell w⁻¹ :=
  _root_.main (b := bp) (h := hg)


-- created on 2026-10-24
-- updated on 2026-12-26
