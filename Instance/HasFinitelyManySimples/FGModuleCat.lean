module
public import Def.v1.Atlas.TensorCategories.code.VecSemisimple
@[expose] public section


namespace VecSemisimple

section

variable (k : Type u) [Field k]

/-- `FGModuleCat k` is a semisimple category: every finite-dimensional `k`-vector
space splits as a direct sum of `dim_k(X)` copies of the simple object `k`. -/
instance hasFinitelyManySimples_vec :
    TensorCategories.HasFinitelyManySimples (FGModuleCat.{u} k) where
  finiteSimples := ⟨1, fun _ => FGModuleCat.of k k, ⟨fun _ => simple_of_k k,
    fun X _hX => ⟨0, ⟨simple_iso_of_k k X⟩⟩⟩⟩

end

end VecSemisimple
