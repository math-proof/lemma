module
public import Class.v1.Atlas.GeometryOfManifolds.code.Counterexamples
@[expose] public section


/-- The rank of a product of free abelian groups is the sum of the ranks. -/
instance freeAbelianRank_prod {A B : Type*} [CommGroup A] [CommGroup B]
    [FreeAbelianRank A] [FreeAbelianRank B] :
    FreeAbelianRank (A × B) where
  rank := FreeAbelianRank.rank (G := A) + FreeAbelianRank.rank (G := B)
