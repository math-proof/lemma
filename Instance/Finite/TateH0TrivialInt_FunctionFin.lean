module
public import Mathlib.RepresentationTheory.Invariants
public import Def.v1.Atlas.NumberTheoryI.code.TateCohomology.Part2
public import Def.v1.Atlas.NumberTheoryI.code.TateCohomology.Part7


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/TateCohomology.lean -/
namespace TateCohomology

instance tateH0.finite_trivial_finFun {G₀ : Type} [Group G₀] [Fintype G₀] (n : ℕ) :
    Finite (tateH0 (Rep.trivial ℤ G₀ (Fin n → ℤ))) :=
  Finite.of_equiv _ (tateH0_equiv_pi_zmod n).symm

end TateCohomology
