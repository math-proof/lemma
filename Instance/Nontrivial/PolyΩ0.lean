module
public import Theorem.v1.Atlas.GeometryOfManifolds.code.PolynomialDFS.Part2
@[expose] public section


/-- Nontriviality instance for polynomial $0$-forms. -/
instance instNontrivialPolyΩ0 : Nontrivial (PolyΩ 0) := ⟨⟨0, 1, polyOmega_zero_nontrivial⟩⟩
