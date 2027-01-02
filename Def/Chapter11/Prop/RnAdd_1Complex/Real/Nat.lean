module
public import Def.Chapter11.Real.RnAdd_1.Nat
@[expose] public section


namespace Chapter11

open scoped SchwartzMap FourierTransform Laplacian BigOperators Pointwise in
/-- A tempered distribution has support in the future half-space `{t ≤ -T}` if it
is annihilated by every Schwartz function vanishing there. -/
noncomputable def HasSupportInFutureHalfSpace (n : ℕ) (T : ℝ) (u : 𝓢'(Rn (n + 1), ℂ)) : Prop :=
  ∀ φ : 𝓢(Rn (n + 1), ℂ),
    (∀ x : Rn (n + 1), lastCoord n x ≥ -T → φ x = 0) → u φ = 0

end Chapter11
