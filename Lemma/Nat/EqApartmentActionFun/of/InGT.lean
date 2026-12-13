module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.BNPair.TKernel.Part2


/--
[BNPair.T_acts_trivially_on_apartment](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/TKernel.lean)
-/
@[path]
private lemma main
  [Group G]
  {M : CoxeterMatrix B_idx}
  {b : BNPair G M}
  {n : b.N}
  {w : M.Group}
-- given
  (hn : (n : G) ∈ b.T) :
-- imply
  b.apartmentActionFun n w = w := by
-- proof
  simp [BNPair.apartmentActionFun, (b.π_ker n).mpr hn]

/--
[BNPair.T_subgroupOf_eq_ker](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/TKernel.lean)
-/
@[path]
private lemma t_subgroupOf_eq_ker
  [Group G]
  {M : CoxeterMatrix B_idx}
  {b : BNPair G M} :
-- imply
  b.T.subgroupOf b.N = b.π.ker := by
-- proof
  ext ⟨x, hx⟩
  simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
  exact (b.π_ker ⟨x, hx⟩).symm

/--
[BNPair.quotientToW_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/TKernel.lean)
-/
@[path]
private lemma quotientToW_injective
  [Group G]
  {M : CoxeterMatrix B_idx}
  {b : BNPair G M} :
-- imply
  Function.Injective b.quotientToW := by
-- proof
  unfold BNPair.quotientToW
  rw [← MonoidHom.ker_eq_bot_iff]
  rw [QuotientGroup.ker_lift]
  rw [← t_subgroupOf_eq_ker]
  exact QuotientGroup.map_mk'_self _

/--
[BNPair.quotientToW_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/TKernel.lean)
-/
@[path]
private lemma quotientToW_surjective
  [Group G]
  {M : CoxeterMatrix B_idx}
  {b : BNPair G M} :
-- imply
  Function.Surjective b.quotientToW := by
-- proof
  intro w
  obtain ⟨n, hn⟩ := b.π_surj w
  exact ⟨QuotientGroup.mk n, by simp [BNPair.quotientToW, hn]⟩

/--
[BNPair.quotientToW_bijective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/TKernel.lean)
-/
@[path]
private lemma quotientToW_bijective
  [Group G]
  {M : CoxeterMatrix B_idx}
  {b : BNPair G M} :
-- imply
  Function.Bijective b.quotientToW :=
-- proof
  ⟨quotientToW_injective, quotientToW_surjective⟩


-- created on 2026-10-24
-- updated on 2026-12-13
