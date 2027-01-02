module
public import Structure.IsEllipticOperatorOnManifold.Nat.Function_FunctionMultiIndex_Function.All_ImpGtMultiIndexDegree_OrderEqCoeff.FunctionMultiIndex_FunctionFunctionS.All_Eq_Sum_Coeff.All_FunctionNe_0BijectivePrincipalSymbolAtCoeff
@[expose] public section
open ContinuousLinearMap Finset Manifold


/-- The principal symbol of an elliptic operator on a manifold, evaluated at $(x, \xi)$. -/
noncomputable def IsEllipticOperatorOnManifold.symbol
    {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [CompactSpace M] [IsManifold (𝓡 n) ⊤ M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : (M → E) → (M → F)}
    (hL : IsEllipticOperatorOnManifold n M L) (x : M) (ξ : Fin n → ℝ) : E →L[ℝ] F :=
  principalSymbolAt (k := hL.order) hL.coeff x ξ
