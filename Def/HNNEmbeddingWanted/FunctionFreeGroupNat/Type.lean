module
public import Def.HNNEmbeddingWanted.Type.Type
@[expose] public section


namespace MathlibExt.GroupTheory.HNNEmbeddingWanted

noncomputable def alpha (G : Type*) [Group G] : FreeGroup ℕ →* K G :=
  FreeGroup.lift (fun i : ℕ => (bK G ^ (-(i : ℤ))) * aK G * (bK G ^ ((i : ℤ))))

end MathlibExt.GroupTheory.HNNEmbeddingWanted
