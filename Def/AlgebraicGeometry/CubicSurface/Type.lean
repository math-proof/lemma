module
public import Structure.AlgebraicGeometry.CubicSurface
@[expose] public section


namespace AlgebraicGeometry

open MvPolynomial in
/-- The Fermat cubic surface `x₀³ + x₁³ + x₂³ + x₃³ = 0`. -/
noncomputable def fermatCubicSurface (k : Type*) [Field k] : CubicSurface k where
  defining := X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 + X 3 ^ 3
  isHomogeneous := by
    have h : ∀ i : Fin 4, ((X i : MvPolynomial (Fin 4) k) ^ 3).IsHomogeneous 3 := fun i => by
      simpa using (isHomogeneous_X k i).pow 3
    exact (((h 0).add (h 1)).add (h 2)).add (h 3)
  defining_ne_zero := by
    intro h
    have := congrArg (aeval (![1, 0, 0, 0] : Fin 4 → k)) h
    simp at this

open MvPolynomial in
/-- The triple hyperplane `x₀³ = 0`, a degenerate (non-reduced) boundary example. -/
noncomputable def triplePlane (k : Type*) [Field k] : CubicSurface k where
  defining := X 0 ^ 3
  isHomogeneous := by simpa using (isHomogeneous_X k 0).pow 3
  defining_ne_zero := pow_ne_zero 3 (X_ne_zero 0)

end AlgebraicGeometry
