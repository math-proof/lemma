import Lemma.List.Permute__Neg.eq.Cons_EraseIdx
import Lemma.List.Permute.eq.Rotate_SubLength_1.GtLength_0
open List


/--
attribute generated:
- [path](?lemma=List.Rotate_SubLength_1.eq.Cons_DropLast.of.GtLength_0)
- [comm](?lemma=List.Cons_DropLast.eq.Rotate_SubLength_1.of.GtLength_0)
-/
@[path, comm]
private lemma main
  {s : List ℕ}
-- given
  (h : s.length > 0) :
-- imply
  s.rotate (s.length - 1) = s[s.length - 1] :: s.dropLast := by
-- proof
  rw [Rotate_SubLength_1.eq.Permute.GtLength_0 h]
  rw [Permute__Neg.eq.Cons_EraseIdx]
  simp


-- created on 2025-12-03
-- updated on 2026-12-31
