/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ImaginaryQuadraticDiscriminant.lean -/

module

public import Def.NumberTheory.DirichletCharacter.Quadratic
public import Theorem.Nat.DirichletCharacter.Quadratic
public import Theorem.NumberTheory.ImaginaryQuadraticDiscriminant

@[expose] public section

set_option autoImplicit false

/-!
# Imaginary quadratic discriminants

This file specializes the canonical predicate `MetaMathlibExt.IsFundamentalDiscriminant` to
negative discriminants and packages conductor--fundamental-discriminant decompositions.
-/


namespace ImaginaryQuadraticDiscriminant

namespace ImaginaryQuadraticDiscriminantDecomposition

/-- Construct a decomposition from its conductor, fundamental discriminant, and equation. -/
def ofFundamental (D u D_K : Int) (hu : u ≥ 1)
    (hD_K : IsFundamentalImaginaryQuadraticDiscriminant D_K)
    (hD : D = u ^ 2 * D_K) : ImaginaryQuadraticDiscriminantDecomposition D :=
  ⟨u, D_K, hu, hD_K, hD⟩

end ImaginaryQuadraticDiscriminantDecomposition
end ImaginaryQuadraticDiscriminant
