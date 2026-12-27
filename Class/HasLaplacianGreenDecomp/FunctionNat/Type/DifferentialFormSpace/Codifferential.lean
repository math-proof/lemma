module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Structure.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part10
@[expose] public section
open DifferentialFormSpace


/-- Typeclass packaging the existence of a Green-operator decomposition for the
Hodge Laplacian. -/
class HasLaplacianGreenDecomp
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (cod : @Codifferential Ω VF inst) where
  green_decomp : Nonempty (@HasGreenOperatorDecomp Ω VF inst (fun α => laplacian cod α))
