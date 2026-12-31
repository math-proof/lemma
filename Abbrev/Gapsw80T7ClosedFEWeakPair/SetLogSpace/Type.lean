module
public import Mathlib
@[expose] public section


namespace P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T7ClosedFEWeakPair

open _root_.NumberField _root_.NumberField.Units.dirichletUnitTheorem in
abbrev gapsw80_t7_unitBox (K : Type) [Field K] [NumberField K] : Set (logSpace K) :=
  Set.univ.pi fun _ : {w : InfinitePlace K // w ≠ w₀} => Set.Ico (0 : ℝ) 1

end P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T7ClosedFEWeakPair
