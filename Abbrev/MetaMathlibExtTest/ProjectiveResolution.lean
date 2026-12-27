module
public import Instance.MathlibExtTest.RingTheory.GradedAlgebra.MultigradedBetti
@[expose] public section
open CategoryTheory CategoryTheory.Limits


namespace MetaMathlibExtTest

noncomputable abbrev resolution : ProjectiveResolution Z :=
  ProjectiveResolution.self Z

end MetaMathlibExtTest
