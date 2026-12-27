module
public import Def.v1.Atlas.TensorCategories.code.ZPlusModules.Part2
@[expose] public section


namespace ZPlusModule

/-- Alias for Definition 2.8.3: irreducibility of a `ℤ_+`-module. -/
abbrev def_2_8_3 {ι : Type*} [DecidableEq ι] [Fintype ι]
    {R : ZPlusRing ι} {κ : Type*} [DecidableEq κ] [Fintype κ]
    (M : ZPlusModule R κ) : Prop := M.IsIrreducible

end ZPlusModule
