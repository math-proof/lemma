module
public import Mathlib.RepresentationTheory.Invariants
public import Def.v1.Atlas.NumberTheoryI.code.TateCohomology.Part3
public import Theorem.v1.Atlas.NumberTheoryI.code.TateCohomology.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/TateCohomology.lean -/
namespace TateCohomology

instance tateMinus1.finite_trivial_finFun {G₀ : Type} [Group G₀] [Fintype G₀] (n : ℕ) :
    Finite (tateMinus1 (Rep.trivial ℤ G₀ (Fin n → ℤ))) := by
  haveI : Subsingleton (LinearMap.ker (normMap ℤ G₀ (Rep.trivial ℤ G₀ (Fin n → ℤ)))) := by
    rw [ker_normMap_trivial_finFun n]; infer_instance
  haveI : Subsingleton (tateMinus1 (Rep.trivial ℤ G₀ (Fin n → ℤ))) :=
    Quotient.instSubsingletonQuotient _
  exact Finite.of_subsingleton

end TateCohomology
