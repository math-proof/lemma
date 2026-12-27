module
public import Abbrev.v1.Atlas.GeometryOfManifolds.code.ClassInstances
@[expose] public section


/-- Trivial `Has4ManifoldTopology` instance on $\mathbb{R}^4$ with all intersection-form invariants
($b_2$, signature) set to zero and Euler characteristic $2$. -/
noncomputable instance trivialHas4ManifoldTopology : Has4ManifoldTopology E4Model where
  Q := {
    b₂ := 0
    b₂_plus := 0
    b₂_minus := 0
    rank_decomp := rfl
    signature := 0
    signature_eq := by norm_num
    isEven := false
    bilinForm := fun _ _ => 0
  }
  euler := 2
  euler_eq := by norm_num
