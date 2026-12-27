module
public import Class.HasSymplecticHypersurface.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds.Part3
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part12
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Structure.v1.Atlas.GeometryOfManifolds.code.LefschetzPencils.Part3
@[expose] public section
open DifferentialFormSpace


/-- **Gompf's theorem (1998).**

If $f: M^4 \to \Sigma^2$ is a Lefschetz fibration with $[F] \neq 0 \in H_2(M,\mathbb{R})$,
then $M$ carries a symplectic form $\omega_M$ whose restriction to each generic fiber
is symplectic, exhibiting the fiber as a symplectic submanifold. -/
class IsBlowup
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    {Ω_Mhat : ℕ → Type*} {VF_Mhat : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    [inst_Mhat : DifferentialFormSpace Ω_Mhat VF_Mhat]
    (S : SymplecticManifold Ω_M VF_M) : Prop where
  exists_blowdown :
    ∃ (blowdown : DFSMorphism Ω_Mhat VF_Mhat Ω_M VF_M)
      (numBlowups : ℕ) (_ : 0 < numBlowups)
      (exceptionalClass : Fin numBlowups → Ω_Mhat 2),

      (∀ j, inst_Mhat.d (exceptionalClass j) = 0) ∧

      (∀ j, ¬ ∃ (β : Ω_Mhat 1), inst_Mhat.d β = exceptionalClass j) ∧

      (∀ _j : Fin numBlowups,
        HasLocalQuadraticModel (inst_M := inst_Mhat) (inst_B2 := inst_M) blowdown)
