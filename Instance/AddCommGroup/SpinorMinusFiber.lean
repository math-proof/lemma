module
public import Structure.v1.Atlas.GeometryOfManifolds.code.BundleDFS.Part2
@[expose] public section


namespace SpinCStructureDFS

section

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]

/-- The negative spinor fiber $W^-_x$ inherits an abelian group structure. -/
instance instACGMinus {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ⊤ M]
    (spinc : SpinCStructureDFS I M) (x : M) :
    AddCommGroup (spinc.SpinorMinusFiber x) := spinc.instACG_minus x

end

end SpinCStructureDFS
