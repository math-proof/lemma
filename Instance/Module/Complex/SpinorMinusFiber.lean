module
public import Instance.AddCommGroup.SpinorMinusFiber
@[expose] public section


namespace SpinCStructureDFS

section

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]

/-- The negative spinor fiber $W^-_x$ is a complex vector space. -/
instance instModMinus {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ⊤ M]
    (spinc : SpinCStructureDFS I M) (x : M) :
    Module ℂ (spinc.SpinorMinusFiber x) := spinc.instMod_minus x

end

end SpinCStructureDFS
