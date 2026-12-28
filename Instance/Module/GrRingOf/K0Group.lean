module
public import Instance.SMul.GrRingOf.K0Group
public import Instance.SMul.GrRingOf.K0GroupLemmas
@[expose] public section


namespace FusionRing

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

/-- `K₀(R)` is a left module over the Grothendieck ring `Gr(R)`. -/
instance instModule : Module (GrRingOf R) (K0Group R) where
  one_smul m := by
    ext k
    change R.k0ActLeft (1 : GrRingOf R).coeff m.coeff k = m.coeff k
    simp only [k0ActLeft_apply_eq_grMul_apply_local, k0ActLeft_eq_grMul_local]
    change R.grMul R.grOne m.coeff k = m.coeff k
    exact congrFun (grMul_one_left (R := R) (f := m.coeff)) k
  mul_smul r s m := by
    ext k
    change R.k0ActLeft (r * s).coeff m.coeff k =
           R.k0ActLeft r.coeff (R.k0ActLeft s.coeff m.coeff) k
    rw [k0ActLeft_apply_eq_grMul_apply_local]
    rw [k0ActLeft_apply_eq_grMul_apply_local]
    rw [k0ActLeft_eq_grMul_local]
    change R.grMul (R.grMul r.coeff s.coeff) m.coeff k =
           R.grMul r.coeff (R.grMul s.coeff m.coeff) k
    exact congrFun (grMul_assoc (R := R) (a := r.coeff) (b := s.coeff) (c := m.coeff)) k
  smul_zero r := by
    ext k
    change R.k0ActLeft r.coeff (fun _ => 0) k = 0
    simp only [k0ActLeft_apply_eq_grMul_apply_local, k0ActLeft_eq_grMul_local]
    exact congrFun (grMul_zero (R := R) (a := r.coeff)) k
  smul_add r m₁ m₂ := by
    ext k
    change R.k0ActLeft r.coeff (fun j => m₁.coeff j + m₂.coeff j) k =
           R.k0ActLeft r.coeff m₁.coeff k + R.k0ActLeft r.coeff m₂.coeff k
    simp only [k0ActLeft_apply_eq_grMul_apply_local, k0ActLeft_eq_grMul_local]
    exact congrFun (grMul_left_distrib (R := R)
      (a := r.coeff) (b := m₁.coeff) (c := m₂.coeff)) k
  add_smul r₁ r₂ m := by
    ext k
    change R.k0ActLeft (r₁ + r₂).coeff m.coeff k =
           R.k0ActLeft r₁.coeff m.coeff k + R.k0ActLeft r₂.coeff m.coeff k
    simp only [k0ActLeft_apply_eq_grMul_apply_local, k0ActLeft_eq_grMul_local]
    change R.grMul (fun j => r₁.coeff j + r₂.coeff j) m.coeff k =
           R.grMul r₁.coeff m.coeff k + R.grMul r₂.coeff m.coeff k
    exact congrFun (grMul_right_distrib (R := R)
      (a := r₁.coeff) (b := r₂.coeff) (c := m.coeff)) k
  zero_smul m := by
    ext k
    change R.k0ActLeft (0 : GrRingOf R).coeff m.coeff k = 0
    simp only [k0ActLeft_apply_eq_grMul_apply_local, k0ActLeft_eq_grMul_local]
    change R.grMul (fun _ => 0) m.coeff k = 0
    exact congrFun (grZero_mul (R := R) (a := m.coeff)) k

end

end FusionRing
