module
public import Theorem.v1.Atlas.GeometryOfManifolds.code.PolynomialDFS.Part2
@[expose] public section


/-- Nontriviality instance for polynomial $1$-forms. -/
instance instNontrivialPolyΩ1 : Nontrivial (PolyΩ 1) := ⟨⟨0, 1, polyOmega_one_nontrivial⟩⟩
