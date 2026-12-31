module
public import Def.NumberTheory.NumberField.CompletedDedekindZeta.Package.Part42
@[expose] public section


namespace P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T9ClassSumA1Closure

open _root_.NumberField in
open scoped _root_.Classical in
noncomputable abbrev gapsw80_t9_covolRepr (K : Type) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) : ℝ :=
  ZLattice.covolume (E := mixedEmbedding.mixedSpace K)
    (mixedEmbedding.idealLattice K (gapsw80_t9_classRepr K C))

end P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T9ClassSumA1Closure
