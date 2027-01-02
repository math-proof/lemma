module
public import Def.K0Coh.K0Coh.CohSheaf.SmoothCurveK0Data
@[expose] public section


open K0Gen

/-- The map `(r, d) ↦ r·[O_X] + d·[O_x]` from `ℤ × ℤ` into `K^0(Coh X)`. -/
def K0Gen.rankDegToK0 (X : SmoothCurveK0Data) : ℤ × ℤ →+ K0Coh X where
  toFun := fun ⟨r, d⟩ => r • K0Gen.K0Coh.classOf X X.O_X + d • K0Gen.K0Coh.classOf X X.O_x
  map_zero' := by simp
  map_add' := by intro ⟨r₁, d₁⟩ ⟨r₂, d₂⟩; simp only [add_smul]; ac_rfl
