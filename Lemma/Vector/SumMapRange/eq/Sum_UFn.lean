import Lemma.Vector.EqGetRange
import Lemma.Vector.Sum.eq.Sum_Get
open Vector


/--
attribute generated:
- [path](?lemma=Vector.SumMapRange.eq.Sum_UFn)
- [fin](?lemma=Vector.SumMapRange.eq.Sum_UFn)
-/
@[path, fin]
private lemma main
  [AddCommMonoid α]
-- given
  (v : Fin n → α) :
-- imply
  ((List.Vector.range n).map v).sum = ∑ i : Fin n, v ⟨i.val, i.isLt⟩ := by
-- proof
  rw [Sum.eq.Sum_Get]
  congr 1
  funext i
  simp [GetElem.getElem, EqGetRange.fin]

@[path, Fun]
private lemma Fun
  [AddCommMonoid α]
-- given
  (v : Fin n → α) :
-- imply
  ((Function.range n).map v).sumFin = ∑ i : Fin n, v[i] := by
-- proof
  rw [Sum.eq.Sum_Get.fun]
  congr 1


-- created on 2026-08-07
-- updated on 2026-11-30
