module
public import Def.RingTheory.GradedAlgebra.MultigradedPoincarePolynomial
public import Theorem.Int.GradedAlgebra.MultigradedPoincarePolynomial
public import Def.MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincarePolynomial.Part4
open scoped DirectSum
open CategoryTheory CategoryTheory.Limits


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/RingTheory/GradedAlgebra/MultigradedPoincarePolynomial.lean -/
noncomputable section

namespace MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincarePolynomial

theorem inclInjAux : ∀ (α : Fin n →₀ Int) (i : ℕ),
    Function.Injective ⇑(ModuleCat.Hom.hom ((inclFn α).f i)) := by
  intro α i x y _
  have _hs := compTermSubsingleton α i
  have hx0 : x = 0 := Subsingleton.elim _ _
  have hy0 : y = 0 := Subsingleton.elim _ _
  rw [hx0, hy0]

theorem rangeEqAux : ∀ (α : Fin n →₀ Int) (i : ℕ),
    LinearMap.range (ModuleCat.Hom.hom ((inclFn α).f i)) =
      MetaMathlibExt.baseChangedDegreePiece targetGraded resolution ι resFree i α := by
  intro α i
  have _hDom := compTermSubsingleton α i
  have _hCod := baseSubsingleton i
  rw [pieceIsBot i α]
  apply le_antisymm
  · rintro y ⟨w, rfl⟩
    have hw0 : w = 0 := Subsingleton.elim _ _
    have hmap0 : ModuleCat.Hom.hom ((inclFn α).f i) 0 = 0 :=
      Subsingleton.elim _ _
    rw [hw0, hmap0]
    exact Submodule.zero_mem _
  · exact bot_le

end MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincarePolynomial
end
