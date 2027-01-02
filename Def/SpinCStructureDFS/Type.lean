module
public import Structure.SpinCStructureDFS.Function.Function.All_AddCommGroupSpinorPlusFiber.All_ModuleComplexSpinorPlusFiber.All_AddCommGroupSpinorMinusFiber.All_ModuleComplexSpinorMinusFiber.All_Function_FunctionSpinorPlusFiber_SpinorMinusFiber.All_Function_FunctionSpinorMinusFiber_SpinorPlusFiber.Int
@[expose] public section


namespace SpinCStructureDFS

/-- Sections $\Gamma(W^+)$ of the positive spinor bundle. -/
def SectionsPlus {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold I ⊤ M]
    (spinc : SpinCStructureDFS I M) : Type _ :=
  SmoothSections spinc.SpinorPlusFiber

/-- Sections $\Gamma(W^-)$ of the negative spinor bundle. -/
def SectionsMinus {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold I ⊤ M]
    (spinc : SpinCStructureDFS I M) : Type _ :=
  SmoothSections spinc.SpinorMinusFiber

end SpinCStructureDFS
