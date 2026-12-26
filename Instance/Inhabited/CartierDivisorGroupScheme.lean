module
public import Def.v1.Atlas.AlgebraicGeometryI.code.CartierDivisorScheme.Part2
@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite


namespace CartierDivisorScheme

section

variable (X : Scheme.{u}) [IsIntegral X]

/-- The Cartier divisor group of `X` is inhabited by the trivial datum. -/
noncomputable instance instInhabitedCartierDivisorGroupScheme :
    Inhabited (CartierDivisorGroupScheme X) :=
  ⟨⟨PUnit, fun _ => ⊤, by simp, fun _ => 1, fun _ _ h => by
    simp only [MonoidHom.mem_range]
    exact ⟨1, by simp [structureUnitsToFunctionFieldUnits]⟩⟩⟩

end

end CartierDivisorScheme
