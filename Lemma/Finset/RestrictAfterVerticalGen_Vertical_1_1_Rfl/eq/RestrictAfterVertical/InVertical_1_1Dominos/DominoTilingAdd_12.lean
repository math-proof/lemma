import Initialize.Tactic.Attr.Basic
import Def.Combinatorics.Tiling.DominoTilings.Part9
open DominoTilings Domino DominoTiling Finset


/--
[DominoTilings](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/Details/DominoTilings.lean)
-/
@[path]
private lemma main
-- given
  (T : DominoTiling (n + 1) 2)
  (h₀ : vertical_1_1 ∈ T.dominos) :
-- imply
  restrictAfterVerticalGen T vertical_1_1 h₀ rfl = restrictAfterVertical T h₀ := by
-- proof
  -- The two functions produce the same result because they use the same
  -- erase and shift operations, just with different proof terms
  rfl


-- created on 2026-10-20
-- updated on 2026-12-31
