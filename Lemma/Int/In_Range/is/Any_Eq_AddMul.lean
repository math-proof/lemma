import Def.Data.List.Range
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.In_Range.is.Any_Eq_AddMul)
- [comm](?lemma=Int.In_Range.is.Any_Eq_AddMul)
- [mp](?lemma=Int.In_Range.is.Any_Eq_AddMul)
- [mpr](?lemma=Int.In_Range.is.Any_Eq_AddMul)
-/
@[path, comm, mp, mpr]
private lemma main
  {x a b d : ℤ} :
-- imply
  x ∈ Range a b d ↔
    ∃ k ∈ List.range (((b - a) * d.sign + |d| - 1) / |d|).toNat,
      x = a + (k : ℤ) * d := by
-- proof
  simp [Range, List.mem_map, List.mem_range, eq_comm]


-- created on 2026-09-06
