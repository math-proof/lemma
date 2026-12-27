module
public import Def.v1.Atlas.GeometryOfManifolds.code.FourManifoldsSW.Part8
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.FourManifoldsSW
public import Class.v1.Atlas.GeometryOfManifolds.code.SpinCConnectionsAffine
public import Structure.DeterminantLineBundle.TypeInstACGLInstModL.FunctionSectionsPlusSpincFunction_SectionsL.All_Eq_NegWedge_product
@[expose] public section


/-- **A spin-c connection is determined by its induced connection on the determinant line
bundle $L = \wedge^2 S^+$.** The map sending a spin-c connection $A$ to the induced
connection on $L$ is a bijection. -/
class SpinCConnectionDetermination
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    {Ω1 Ω2 : Type*} [AddCommGroup Ω1] [Module ℝ Ω1] [AddCommGroup Ω2] [Module ℝ Ω2]
    (spinc : SpinCStructure M Ω1 Ω2)
    [aff : SpinCConnectionsAffine spinc] where
  ConnectionOnL : Type
  induced_on_L : aff.ConnectionSpace → ConnectionOnL
  connection_determines_spinc : ∀ (A₁ A₂ : aff.ConnectionSpace),
    induced_on_L A₁ = induced_on_L A₂ → A₁ = A₂
  connection_surjective : ∀ (B : ConnectionOnL),
    ∃ (A : aff.ConnectionSpace), induced_on_L A = B

attribute [instance] DeterminantLineBundle.instACGL DeterminantLineBundle.instModL
