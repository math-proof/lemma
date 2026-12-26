module
public import Theorem.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part2
public import Class.v1.Atlas.TensorCategories.code.FrobeniusPerron
@[expose] public section


namespace FusionRing.PerronFrobeniusFin2

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

noncomputable instance : HasPerronFrobeniusProperty (Fin 2) where
  pfEigenvec := fun M hM =>
    ⟨pfEigenvalue M, pfEigenvec M,
     pfEigenvalue_pos M hM, pfEigenvec_pos M hM, pfEigenvec_is_eigenvec M hM⟩
  pfUnique := fun M hM r₁ r₂ v w hv hev hw hew =>
    pfUnique_fin2 M hM r₁ r₂ v w hv hev hw hew

end

end FusionRing.PerronFrobeniusFin2
