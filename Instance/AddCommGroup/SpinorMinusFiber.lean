module
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Analysis.Complex.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.BundleDFS.Part3
public import Structure.NormalBundleData.Function.Function.All_AddCommGroupNormalFiber.All_ModuleRealNormalFiber.Nat
public import Structure.SpinCStructureDFS.Function.Function.All_AddCommGroupSpinorPlusFiber.All_ModuleComplexSpinorPlusFiber.All_AddCommGroupSpinorMinusFiber.All_ModuleComplexSpinorMinusFiber.All_Function_FunctionSpinorPlusFiber_SpinorMinusFiber.All_Function_FunctionSpinorMinusFiber_SpinorPlusFiber.Int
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
