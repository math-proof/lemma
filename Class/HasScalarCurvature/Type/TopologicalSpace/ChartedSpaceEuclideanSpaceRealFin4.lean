module
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Circle
public import Theorem.v1.Atlas.GeometryOfManifolds.code.FourManifoldsSW
public import Structure.SWModuliSpace.GaugeActionDataSpinc.Type.FunctionSWSolutionSpincQuotientType.All_IsSWSolution.All_IffEqQuotientProjS_GaugeEquivGauge.Int.Nat.Int.LeNatAbsSignedCountNumPoints
public import Structure.HasSWInvariant.GeB₂PlusQHtop1.FunctionSpinCStructure_Ω1Ω2Int.All_ImpAll_NotIsSWSolution_EqSW_0.All_ImpEqS.FiniteBraceSpinc.FunctionIntS.All_EqSW_SW_of_c₁C₁L
@[expose] public section
open Manifold


/-- Typeclass recording a scalar curvature value $s$ for the Riemannian metric on $M$. -/
class HasScalarCurvature
    (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] where
  scalarCurvature : ℝ
