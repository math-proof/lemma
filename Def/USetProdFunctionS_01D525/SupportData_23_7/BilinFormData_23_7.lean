module
public import Structure.BilinFormData_23_7.FunctionFunction𝔥.All_EqNormSqS.All_EqNormSqSSub
public import Structure.SupportData_23_7.SetProdFunctionS𝔥.All_ImpInS_Support
@[expose] public section


def maximalSupport_23_7.{u} {R : Type u} [CommRing R] [IsDomain R]
    {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤} [LE R]
    {wg : WeylGroupData Δ} (B : BilinFormData_23_7 wg) (S : SupportData_23_7 wg) :
    Set ((Δ.𝔥 →ₗ[R] R) × (Δ.𝔥 →ₗ[R] R)) :=
  {p | p ∈ S.support ∧
    ∀ q ∈ S.support, B.normSq (q.2 - q.1) ≤ B.normSq (p.2 - p.1)}
