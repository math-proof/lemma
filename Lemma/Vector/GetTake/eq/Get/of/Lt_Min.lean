import Instance.Data.Fin.Fun
import Instance.Data.Vector.Vector


/--
attribute generated:
- [path](?lemma=Vector.GetTake.eq.Get.of.Lt_Min)
- [fin](?lemma=Vector.GetTake.eq.Get.of.Lt_Min)
-/
@[path, fin]
private lemma main
-- given
  (h : j < d ⊓ n)
  (v : List.Vector α n) :
-- imply
  (v.take d)[j]'(h) = v[j] := by
-- proof
  simp [GetElem.getElem]
  simp [List.Vector.take]
  cases v
  simp [List.Vector.get]

@[path, Fun]
private lemma Fun
-- given
  (h : j < d ⊓ n)
  (v : Fin n → α) :
-- imply
  (Function.take (d ⊓ n) (n := n - d ⊓ n) (fun i => v ⟨i.1, by omega⟩))[j]'(h) = v[j] := by
-- proof
  simp [Function.take]


-- created on 2025-05-31
-- updated on 2026-11-29
