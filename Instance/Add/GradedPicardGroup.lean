module
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.PicardProjective.Part4
@[expose] public section


namespace PicardProjective

/-- Addition in the graded Picard group: induced from multiplication of fractions. -/
noncomputable instance gradedPicardGroupAdd (σ : Type*) (k : Type*) [Field k] :
    Add (GradedPicardGroup σ k) :=
  ⟨Quotient.lift₂ (fun p q => ⟦p.mul σ k q⟧)
    (fun _ _ _ _ hp hq => Quotient.sound (mul_compat σ k hp hq))⟩

end PicardProjective
