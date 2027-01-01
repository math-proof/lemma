module
public import Abbrev.GroupTheory.HNNEmbedding
@[expose] public section


namespace MathlibExt.GroupTheory.HNNEmbeddingWanted

noncomputable def aK (G : Type*) [Group G] : K G :=
  Monoid.Coprod.inr (FreeGroup.of (0 : Fin 2))

noncomputable def bK (G : Type*) [Group G] : K G :=
  Monoid.Coprod.inr (FreeGroup.of (1 : Fin 2))

end MathlibExt.GroupTheory.HNNEmbeddingWanted
