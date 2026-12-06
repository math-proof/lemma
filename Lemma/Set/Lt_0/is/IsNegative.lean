import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.Lt_0.is.IsNegative)
- [mpr](?lemma=Set.Lt_0.of.IsNegative)
-/
@[path, mpr]
private lemma main
  {x : ℝ} :
-- imply
  x < 0 ↔ x ∈ Set.Iio 0 :=
-- proof
  Set.mem_Iio.symm


-- created on 2026-10-07
