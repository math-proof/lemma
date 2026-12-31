import Initialize.Tactic.Attr.Basic
import Structure.DominoTilings.DominoTiling.FinsetDomino.All_SubsetCells_Rectangle.EqBiUnionDominosCellsRectangle.All_Function_DisjointCellsS
open DominoTilings Domino DominoTiling Finset


/--
[DominoTilings](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/Details/DominoTilings.lean)
-/
@[path]
private lemma main
  {h₀ h₁ : Domino}
  {k : ℕ}
-- given
  (h₂ : h₀.cell1.1 ≥ k + 1)
  (h₃ : h₀.cell2.1 ≥ k + 1)
  (h₄ : h₁.cell1.1 ≥ k + 1)
  (h₅ : h₁.cell2.1 ≥ k + 1)
  (h₆ : h₀.shiftNeg k h₂ h₃ = h₁.shiftNeg k h₄ h₅) :
-- imply
  h₀ = h₁ := by
-- proof
  have h1 := congrArg (·.cell1) h₆
  have h2 := congrArg (·.cell2) h₆
  unfold shiftNeg at h1 h2
  simp only [Prod.mk.injEq] at h1 h2
  have hc1_1 : h₀.cell1.1 = h₁.cell1.1 := by omega
  have hc2_1 : h₀.cell2.1 = h₁.cell2.1 := by omega
  cases h₀
  cases h₁
  simp only [Domino.mk.injEq]
  simp only at hc1_1 hc2_1 h1 h2
  constructor <;> ext <;> simp_all


-- created on 2026-10-20
-- updated on 2027-01-01
