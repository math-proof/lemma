module
public import Mathlib
public import Initialize.Tactic.Attr.Basic


public section

/--
Quotient by a normal subgroup is surjective, and its kernel is that subgroup.
-/
@[path]
private lemma main
  [Group G]
  {N : Subgroup G} [N.Normal] :
-- imply
  Function.Surjective (QuotientGroup.mk' N) ∧ MonoidHom.ker (QuotientGroup.mk' N) = N :=
-- proof
  ⟨QuotientGroup.mk'_surjective N, QuotientGroup.ker_mk' N⟩


-- created on 2026-10-24
-- updated on 2026-11-29
