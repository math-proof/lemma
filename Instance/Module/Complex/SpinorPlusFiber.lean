module
public import Instance.AddCommGroup.SpinorPlusFiber
@[expose] public section


namespace SpinCStructureDFS

section

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]

/-- The positive spinor fiber $W^+_x$ is a complex vector space. -/
instance instModPlus {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ⊤ M]
    (spinc : SpinCStructureDFS I M) (x : M) :
    Module ℂ (spinc.SpinorPlusFiber x) := spinc.instMod_plus x

end

end SpinCStructureDFS
