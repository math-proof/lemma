module
public import Abbrev.v1.Atlas.AlgebraicGeometryI.code.K0GeneratorsOverlay
@[expose] public section


open K0Gen

/-- The class `[F] ∈ K^0(Coh X)` of a coherent sheaf `F`. -/
def K0Gen.K0Coh.classOf (X : SmoothCurveK0Data) (F : X.CohSheaf) : K0Coh X :=
  QuotientAddGroup.mk' (sesRelations X) (FreeAbelianGroup.of F)
