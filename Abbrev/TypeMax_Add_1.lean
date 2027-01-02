module
public import Structure.v1.Atlas.TensorCategories.code.BasicMonoidalDefs
public import Structure.v1.Atlas.TensorCategories.code.QuasiTensorFunctor.Part2
@[expose] public section


/-- Top-level alias for `Definition_1_1_2_MonoidalSubcategory`, namespaced for external
use. -/
abbrev def_1_1_2 := @TensorCategories.Definition_1_1_2_MonoidalSubcategory

open TensorCategories in
/-- Reference abbreviation for Definition 1.19.1: a quasi-fiber functor. -/
abbrev Definition_1_19_1_QuasiFiberFunctor := @QuasiFiberFunctor

open TensorCategories in
/-- Reference abbreviation for Definition 1.19.1: a fiber functor. -/
abbrev Definition_1_19_1_FiberFunctor := @FiberFunctor

open TensorCategories in
/-- Reference abbreviation for Definition 1.19.1. -/
abbrev Definition_1_19_1 := @FiberFunctor
