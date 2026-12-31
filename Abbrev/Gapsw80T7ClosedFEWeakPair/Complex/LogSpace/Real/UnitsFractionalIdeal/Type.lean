module
public import Def.NumberTheory.NumberField.CompletedDedekindZeta.Package.Part28
@[expose] public section


namespace P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T7ClosedFEWeakPair

open FLT.Gapsw80T4MultiVarIdealThetaTransformation FLT.Gapsw80T5HeckeThetaKernel in
open _root_.NumberField _root_.NumberField.Units.dirichletUnitTheorem in
open scoped nonZeroDivisors in
noncomputable abbrev gapsw80_t7_integrand (K : Type) [Field K] [NumberField K]
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (r : ℝ)
    (u : logSpace K) : ℂ :=
  gapsw80_t4_multiIdealTheta K J
    (gapsw80_t7_multSq K * gapsw80_t5_yParam K (gapsw80_t5_mkParam K r u))

end P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT.Gapsw80T7ClosedFEWeakPair
