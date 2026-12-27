module
public import Mathlib.RingTheory.Grassmannian
@[expose] public section


/-- Tangent space of the Grassmannian at a point `V`, identified with `Hom(V, W/V)`. -/
abbrev grassmannianTangentSpace (F : Type u) [Field F] (W : Type v) [AddCommGroup W] [Module F W]
    (kk : ℕ) (V : Module.Grassmannian F W kk) : Type v :=
  V.toSubmodule →ₗ[F] (W ⧸ V.toSubmodule)

/-- Cotangent space of the Grassmannian at a point `V`, identified with `Hom(W/V, V)`. -/
abbrev grassmannianCotangentSpace (F : Type u) [Field F] (W : Type v) [AddCommGroup W] [Module F W]
    (kk : ℕ) (V : Module.Grassmannian F W kk) : Type v :=
  (W ⧸ V.toSubmodule) →ₗ[F] V.toSubmodule

/-- The tautological quotient bundle fibre `W/V` at a point `V ∈ Gr(k, W)`. -/
abbrev tautologicalQuotient (F : Type u) [Field F] (W : Type v) [AddCommGroup W] [Module F W]
    (kk : ℕ) (V : Module.Grassmannian F W kk) : Type v :=
  W ⧸ V.toSubmodule
