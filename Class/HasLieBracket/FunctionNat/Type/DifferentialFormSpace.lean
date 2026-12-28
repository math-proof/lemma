module
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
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
