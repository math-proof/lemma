module
public import Abbrev.v1.Atlas.NumberTheoryI.code.Adeles
@[expose] public section


namespace NumberField.Adeles

noncomputable abbrev principalSubgroup {K : Type*} [Field K] [NumberField K] : AddSubgroup (adeleRing (K := K)) :=
  AdeleRing.principalSubgroup (𝓞 K) K

end NumberField.Adeles
