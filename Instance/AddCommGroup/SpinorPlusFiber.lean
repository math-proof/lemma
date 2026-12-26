module
public import Structure.v1.Atlas.GeometryOfManifolds.code.BundleDFS.Part2
@[expose] public section


namespace SpinCStructureDFS

section

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]

/-- The positive spinor fiber $W^+_x$ inherits an abelian group structure. -/
instance instACGPlus {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ⊤ M]
    (spinc : SpinCStructureDFS I M) (x : M) :
    AddCommGroup (spinc.SpinorPlusFiber x) := spinc.instACG_plus x

end

end SpinCStructureDFS
