import Initialize.Tactic.Attr.Basic
import Structure.DominoTilings.DominoTiling.FinsetDomino.All_SubsetCells_Rectangle.EqBiUnionDominosCellsRectangle.All_Function_DisjointCellsS
open DominoTilings Domino DominoTiling Finset


/--
[DominoTilings](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/Details/DominoTilings.lean)
-/
@[path]
private lemma main
-- given
  (d : Domino)
  (k : ℕ)
  (h₀ : d.cell1.1 ≥ k + 1)
  (h₁ : d.cell2.1 ≥ k + 1) :
-- imply
  (d.shiftNeg k h₀ h₁).cell2 = (d.cell2.1 - k, d.cell2.2) :=
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-12-31
