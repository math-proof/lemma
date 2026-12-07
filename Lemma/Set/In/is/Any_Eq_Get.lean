module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In.is.Any_Eq_Get)
- [comm](?lemma=Set.Any_Eq_Get.is.In)
- [mp](?lemma=Set.Any_Eq_Get.of.In)
- [mpr](?lemma=Set.In.of.Any_Eq_Get)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (x : α)
  (s : List α) :
-- imply
  x ∈ s ↔ ∃ i : Fin s.length, x = s[i]'(i.isLt) :=
-- proof
  List.mem_iff_get.trans (exists_congr fun _ => eq_comm)


-- created on 2025-06-14
-- updated on 2026-12-07
