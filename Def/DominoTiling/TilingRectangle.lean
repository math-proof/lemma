module
public import Theorem.Combinatorics.Tiling.DominoBridge.Part2
@[expose] public section


/-- Convert a DominoTiling to a Tiling. -/
def DominoTilings.DominoTiling.toTilingZ {n m : ℕ} (T : DominoTilings.DominoTiling n m) : 
    DominoTilingsZ.Tiling (DominoTilingsZ.Rectangle n m) := {
  dominos := DominoBridge.dominoFinsetToSet T.dominos
  pairwise_disjoint := DominoBridge.toDominoZ_pairwise_disjoint T
  cover := DominoBridge.toDominoZ_cover T
}
