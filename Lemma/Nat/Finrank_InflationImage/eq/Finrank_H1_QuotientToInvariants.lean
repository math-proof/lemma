import Mathlib
import Initialize.Tactic.Attr.Basic
import Lemma.Category.LocallyConstantClasses
open CategoryTheory Module groupCohomology


/--
[groupCohomology_finrank_inflationImage_eq_finrank_H1_quotientToInvariants](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_groupCohomology_finrank_inflationImage_eq_finrank_H1_quotientToInvariants.lean)
-/
@[path]
private lemma main
  {k G : Type u} [Field k] [Group G]
  {S : Subgroup G} [S.Normal] 
  {A : Rep k G} :
-- imply
  finrank k (inflationImage A S) = finrank k (H1 (A.quotientToInvariants S)) :=
-- proof
  LinearMap.finrank_range_of_inj
    ((ModuleCat.mono_iff_injective _).1 (inferInstance : Mono (H1InfRes A S).f))


-- created on 2026-10-23
-- updated on 2026-12-22
