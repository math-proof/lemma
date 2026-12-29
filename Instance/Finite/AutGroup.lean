module
public import Theorem.v1.Atlas.ArithmeticGeometry.code.EllipticCurves.Part2
@[expose] public section


namespace WeierstrassCurve.WeierstrassCurve.Affine.Point.WeierstrassCurve

section

variable {R : Type*} [CommRing R] (A B : R)
variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} [DecidableEq F]
variable {F : Type*} [Field F] {W : WeierstrassCurve F} [W.IsShortNF] [W.IsElliptic]

instance autGroup_finite [NeZero (2 : F)] [NeZero (3 : F)] :
    Finite (autGroup F W) := by
  have h2 := NeZero.ne (2 : F)
  have h3 := NeZero.ne (3 : F)
  let f : autGroup F W → rootsOfUnity 12 F := fun C =>
    ⟨(C : VariableChange F).u,
     (mem_rootsOfUnity 12 _).mpr (autGroup_u_pow_twelve C.2 h2 h3)⟩
  apply Finite.of_injective f
  intro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ h
  change C₁ • W = W at hC₁
  change C₂ • W = W at hC₂
  have hu : C₁.u = C₂.u := congr_arg Subtype.val h
  exact Subtype.ext (VariableChange.ext hu
    (by rw [aut_r_eq_zero hC₁ h2 h3, aut_r_eq_zero hC₂ h2 h3])
    (by rw [aut_s_eq_zero hC₁ h2, aut_s_eq_zero hC₂ h2])
    (by rw [aut_t_eq_zero hC₁ h2 h3, aut_t_eq_zero hC₂ h2 h3]))

end

end WeierstrassCurve.WeierstrassCurve.Affine.Point.WeierstrassCurve
