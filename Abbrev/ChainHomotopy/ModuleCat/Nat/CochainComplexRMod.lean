module
public import Abbrev.ChainHomotopy.TypeAdd_1.Type
@[expose] public section


namespace ChainHomotopy

abbrev cochainObject {R : Type v} [Ring R] (C : CochainComplexRMod R) (n : ℕ) : ModuleCat R := C.X n

noncomputable abbrev cochainCohomology {R : Type v} [Ring R] (C : CochainComplexRMod R) (n : ℕ) : ModuleCat R := C.homology n

end ChainHomotopy
