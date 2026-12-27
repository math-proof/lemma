module
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds.Part3
public import Def.v1.Atlas.GeometryOfManifolds.code.HamiltonianVectorFields
@[expose] public section
open DifferentialFormSpace


/-- Interface providing a **Lie bracket** $[X, Y]$ of vector fields characterised by the
identity $\iota_{[X, Y]} \alpha = \mathcal{L}_X (\iota_Y \alpha) - \iota_Y (\mathcal{L}_X \alpha)$
for every form $\alpha$ of positive degree. -/
class HasLieBracket (Ω : ℕ → Type*) (VF : Type*) [inst : DifferentialFormSpace Ω VF] where
  bracket : VF → VF → VF
  bracket_ι_eq : ∀ (X Y : VF) {p : ℕ} (α : Ω (p + 1)),
    inst.ι (bracket X Y) α = inst.L X (inst.ι Y α) - inst.ι Y (inst.L X α)
