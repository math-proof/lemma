module
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.Group.Units
public import Abbrev.NumberField.TypeMax.Type.Type
public import Theorem.Nat.NumberField.Idele
public import Def.MathlibExtTest.NumberTheory.NumberField.Idele


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/NumberTheory/NumberField/Idele.lean -/
/-
Author: @toskua, Avocado
-/
noncomputable section

open NumberField IsDedekindDomain

section TestIntRational

example (u : (AdeleRing ℤ ℚ)ˣ) :
    testIdeleToAdeleUnits (testAdeleUnitsToIdele u) = u := by
  simp [testAdeleUnitsToIdele, testIdeleToAdeleUnits]

example (x : TopologicalIdeleGroup ℤ ℚ) :
    testAdeleUnitsToIdele (testIdeleToAdeleUnits x) = x := by
  simp [testAdeleUnitsToIdele, testIdeleToAdeleUnits]

example (x : ℚˣ) (v : InfinitePlace ℚ) :
    (TopologicalIdeleGroup.principalEmbedding ℤ ℚ x).1 v =
      Units.map (algebraMap ℚ v.Completion).toMonoidHom x := by
  rw [TopologicalIdeleGroup.principalEmbedding_fst,
    TopologicalIdeleGroup.infinitePrincipalEmbedding_apply (R := ℤ)]

example (x : ℚˣ) (v : HeightOneSpectrum ℤ) :
    (TopologicalIdeleGroup.principalEmbedding ℤ ℚ x).2 v =
      Units.map (algebraMap ℚ (v.adicCompletion ℚ)).toMonoidHom x := by
  rw [TopologicalIdeleGroup.principalEmbedding_snd,
    TopologicalIdeleGroup.finitePrincipalEmbedding_apply]

end TestIntRational
end
