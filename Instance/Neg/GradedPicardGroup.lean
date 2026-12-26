module
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.PicardProjective.Part4
@[expose] public section


namespace PicardProjective

/-- Negation in the graded Picard group: induced from inversion of fractions. -/
noncomputable instance gradedPicardGroupNeg (σ : Type*) (k : Type*) [Field k] :
    Neg (GradedPicardGroup σ k) :=
  ⟨Quotient.lift (fun p => ⟦p.inv σ k⟧)
    (fun _ _ h => Quotient.sound (inv_compat σ k h))⟩

end PicardProjective
