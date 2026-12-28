module
public import Instance.SMul.GrRingOf.K0Group
public import Instance.SMul.GrRingOf.Op.K0Group
public import Instance.SMul.GrRingOf.K0GroupRightLemmas
@[expose] public section


namespace FusionRing

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

/-- The left and right actions of the Grothendieck ring on `K₀(R)` commute, equipping it
with a `Gr(R)`-bimodule structure. -/
instance instSMulCommClass :
    SMulCommClass (GrRingOf R) (GrRingOf R)ᵐᵒᵖ (K0Group R) where
  smul_comm r s m := by
    ext l
    show R.k0ActLeft r.coeff (R.k0ActRight m.coeff s.unop.coeff) l =
         R.k0ActRight (R.k0ActLeft r.coeff m.coeff) s.unop.coeff l
    rw [k0ActLeft_apply_eq_grMul_apply_local]
    rw [k0ActLeft_eq_grMul_local]
    exact congr_fun (k0_bimodule_compat_local (R := R) (r := r.coeff)
      (m := m.coeff) (s := s.unop.coeff)) l

end

end FusionRing
