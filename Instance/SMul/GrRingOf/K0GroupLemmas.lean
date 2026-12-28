module
public import Theorem.v1.Atlas.TensorCategories.code.GrothendieckRing.Part2
public import Def.v1.Atlas.TensorCategories.code.K0Bimodule
public import Def.v1.Atlas.TensorCategories.code.GrothendieckRing
@[expose] public section
set_option maxHeartbeats 800000
open Finset FusionRing


namespace FusionRing

lemma k0ActLeft_eq_grMul_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} {r p : ι → ℤ} :
    R.k0ActLeft r p = R.grMul r p := by
  funext k
  simp only [k0ActLeft, grMul]
  congr 1; ext i; congr 1; ext j; congr 1
  exact_mod_cast (R.N_star_transpose i j k).symm

lemma k0ActLeft_apply_eq_grMul_apply_local [DecidableEq ι] [Fintype ι]
    {R : FusionRing ι} (r p : ι → ℤ) (k : ι) :
    R.k0ActLeft r p k = R.grMul r p k :=
  congrFun (k0ActLeft_eq_grMul_local (R := R) (r := r) (p := p)) k

end FusionRing
