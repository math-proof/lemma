module
public import Abbrev.Type.Grassmannian.Nat.Type.Type
@[expose] public section


section

variable (F : Type u) [Field F] (W : Type v) [AddCommGroup W] [Module F W]

/-- The tautological quotient `W/V` is a finite `F`-module. -/
instance tautologicalQuotient_finite (kk : ℕ) (V : Module.Grassmannian F W kk) :
    Module.Finite F (tautologicalQuotient F W kk V) :=
  V.finite_quotient

end
