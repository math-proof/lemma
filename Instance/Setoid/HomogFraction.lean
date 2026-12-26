module
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.PicardProjective.Part2
@[expose] public section


namespace PicardProjective

/-- The setoid on homogeneous fractions induced by the Pic equivalence relation. -/
instance homogFractionSetoid (σ : Type*) (k : Type*) [Field k] :
    Setoid (HomogFraction σ k) where
  r := HomogFraction.PicEquiv σ k
  iseqv := ⟨HomogFraction.PicEquiv.rfl' σ k,
            fun h => HomogFraction.PicEquiv.symm' σ k h,
            fun h1 h2 => HomogFraction.PicEquiv.trans' σ k h1 h2⟩

end PicardProjective
