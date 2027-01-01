module
public import Def.HNNEmbeddingWanted.Type.Type
@[expose] public section


namespace MathlibExt.GroupTheory.HNNEmbeddingWanted

noncomputable def beta (G : Type*) [Group G] (g : ℕ → G) : FreeGroup ℕ →* K G :=
  FreeGroup.lift (fun i : ℕ => Monoid.Coprod.inl (g i) *
      ((aK G ^ (-(i : ℤ))) * bK G * (aK G ^ ((i : ℤ)))))

end MathlibExt.GroupTheory.HNNEmbeddingWanted
