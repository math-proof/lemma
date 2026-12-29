module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
/-!
# Projective numerator degrees for Manin's proof

This file isolates the characteristic-free commutative algebra used to recover the numerator
degrees of two rational functions from primitive projective product and sum coordinates.
-/

@[expose] public section

namespace EllipticCurve.ManinProjectiveDegree

noncomputable section

open Polynomial

universe u

variable {K : Type u} [Field K]

instance : DecidableEq K := Classical.decEq K

instance : DecidableEq K[X] := Classical.decEq K[X]

end
end EllipticCurve.ManinProjectiveDegree

namespace MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo

noncomputable section

universe u

variable {F : Type u} [Field F]

instance : DecidableEq F := Classical.decEq F

end
end MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo
