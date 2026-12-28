module
public import Class.v1.Atlas.GeometryOfManifolds.code.Counterexamples
@[expose] public section


/-- The free abelian group $\mathbb{Z}$ has rank $1$. -/
instance freeAbelianRank_Z : FreeAbelianRank (Multiplicative ℤ) where
  rank := 1
