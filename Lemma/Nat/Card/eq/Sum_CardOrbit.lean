module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraNotes.code.GroupActions
open GroupActions
open MulAction
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[card_eq_sum_orbit_sizes](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GroupActions.lean)
-/
@[path]
private lemma main
  [Group G]
  [MulAction G α]
  [Fintype α]
  [Fintype (orbitRel.Quotient G α)]
  [∀ ω : orbitRel.Quotient G α, Fintype ω.orbit] :
-- imply
  Fintype.card α = ∑ ω : orbitRel.Quotient G α, Fintype.card ω.orbit := by
-- proof
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (selfEquivSigmaOrbits' G α)


/--
[card_eq_sum_orbit_sizes](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GroupActions.lean)
-/
public abbrev GroupActions.card_eq_sum_orbit_sizes := @_root_.main



/--
[card_orbit_eq_index_stabilizer](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GroupActions.lean)
-/
@[path]
private lemma card_orbit_eq_index_stabilizer_path
  [Group G]
  [MulAction G α]
  {s : α} :
-- imply
  (stabilizer G s).index = (orbit G s).ncard :=
-- proof
  MulAction.index_stabilizer G s


-- created on 2026-10-24
-- updated on 2026-12-30