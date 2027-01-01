module
public import Def.GroupTheory.HNNEmbedding
@[expose] public section


namespace MathlibExt.GroupTheory.HNNEmbeddingWanted

open SemidirectProduct in
noncomputable def psiA : FreeGroup (Fin 2) →* (FreeGroup ℤ ⋊[shiftHom] Multiplicative ℤ) :=
  FreeGroup.lift (fun i : Fin 2 => if i = (0 : Fin 2) then inl (FreeGroup.of (0:ℤ)) else inr
      (Multiplicative.ofAdd (1:ℤ)))

open SemidirectProduct in
noncomputable def psiB : FreeGroup (Fin 2) →* (FreeGroup ℤ ⋊[shiftHom] Multiplicative ℤ) :=
  FreeGroup.lift (fun i : Fin 2 => if i = (0 : Fin 2) then inr (Multiplicative.ofAdd (1:ℤ)) else inl
      (FreeGroup.of (0:ℤ)))

end MathlibExt.GroupTheory.HNNEmbeddingWanted
