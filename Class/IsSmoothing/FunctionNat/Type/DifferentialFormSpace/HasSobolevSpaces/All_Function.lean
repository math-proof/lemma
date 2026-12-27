module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part7
public import Class.HasSobolevSpaces.FunctionNat.Type.DifferentialFormSpace
@[expose] public section
open DifferentialFormSpace


/-- A *smoothing operator* $S$: linear and raises Sobolev regularity by at least one
order (and by two when iterated). -/
class IsSmoothing {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [sob : HasSobolevSpaces Ω VF]
    (S : ∀ {p : ℕ}, Ω (p + 1) → Ω (p + 1)) : Prop where
  S_add : ∀ {p : ℕ} (a b : Ω (p + 1)), S (a + b) = S a + S b
  S_smul : ∀ {p : ℕ} (r : ℝ) (a : Ω (p + 1)), S (r • a) = r • S a
  sobolev_improvement : ∀ (s : ℕ) {p : ℕ} (α : Ω (p + 1)),
    sob.IsSobolevRegular s α → sob.IsSobolevRegular (s + 1) (S α)
  compact_improvement : ∀ (s : ℕ) {p : ℕ} (α : Ω (p + 1)),
    sob.IsSobolevRegular s α → sob.IsSobolevRegular (s + 2) (S (S α))
