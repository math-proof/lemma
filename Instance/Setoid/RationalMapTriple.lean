module
public import Theorem.v1.Atlas.EllipticCurves.code.Isogenies.Part2
@[expose] public section


namespace IsogenyStandardForm.WithCurveData

section

variable {F : Type u} [Field F]
variable (α : WithCurveData F)

/-- `RationalMapTriple` modulo equivalence is a `Setoid`, provided `(f₁)` is
prime so that transitivity holds. -/
instance RationalMapTriple.setoid {k : Type u} [CommRing k]
    (f₁ f₂ : MvPolynomial (Fin 3) k)
    [hprime : Fact ((Ideal.span ({f₁} : Set (MvPolynomial (Fin 3) k))).IsPrime)] :
    Setoid (RationalMapTriple f₁ f₂) where
  r := RationalMapTriple.IsEquiv
  iseqv :=
    ⟨fun t => RationalMapTriple.isEquiv_refl t,
     fun h => RationalMapTriple.isEquiv_symm h,
     fun h1 h2 => RationalMapTriple.isEquiv_trans_of_prime hprime.out h1 h2⟩

end

end IsogenyStandardForm.WithCurveData
