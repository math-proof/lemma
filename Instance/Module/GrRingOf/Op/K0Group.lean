module
public import Instance.SMul.GrRingOf.Op.K0Group
public import Instance.SMul.GrRingOf.K0GroupRightLemmas
@[expose] public section


namespace FusionRing

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

/-- `K₀(R)` is a right module over the Grothendieck ring `Gr(R)`, presented as a left module
over `Gr(R)ᵐᵒᵖ`. -/
instance instModuleOp : Module (GrRingOf R)ᵐᵒᵖ (K0Group R) where
  one_smul m := by
    ext k
    show R.k0ActRight m.coeff R.grOne k = m.coeff k
    rw [k0ActRight_one_local]
  mul_smul r s m := by
    ext k

    change R.k0ActRight m.coeff (R.grMul s.unop.coeff r.unop.coeff) k =
           R.k0ActRight (R.k0ActRight m.coeff s.unop.coeff) r.unop.coeff k
    rw [← k0ActRight_mul_assoc_local]
  smul_zero r := by
    ext k
    show R.k0ActRight (fun _ => 0) r.unop.coeff k = 0
    rw [k0ActRight_zero_left_local]
  smul_add r m₁ m₂ := by
    ext k
    show R.k0ActRight (fun k => m₁.coeff k + m₂.coeff k) r.unop.coeff k =
         R.k0ActRight m₁.coeff r.unop.coeff k +
           R.k0ActRight m₂.coeff r.unop.coeff k
    rw [k0ActRight_add_left_local]
  add_smul r₁ r₂ m := by
    ext k
    show R.k0ActRight m.coeff (fun k => r₁.unop.coeff k + r₂.unop.coeff k) k =
         R.k0ActRight m.coeff r₁.unop.coeff k +
           R.k0ActRight m.coeff r₂.unop.coeff k
    rw [k0ActRight_add_right_local]
  zero_smul m := by
    ext k
    show R.k0ActRight m.coeff (fun _ => 0) k = 0
    rw [k0ActRight_zero_right_local]

end

end FusionRing
