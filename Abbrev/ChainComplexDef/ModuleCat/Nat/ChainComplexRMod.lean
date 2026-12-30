module
public import Abbrev.ChainComplexDef.TypeAdd_1.Type
@[expose] public section


namespace ChainComplexDef

abbrev chainObject {R : Type v} [Ring R] (C : ChainComplexRMod R) (n : ℕ) : ModuleCat R := C.X n

noncomputable abbrev chainHomology {R : Type v} [Ring R] (C : ChainComplexRMod R) (n : ℕ) : ModuleCat R := C.homology n

end ChainComplexDef
