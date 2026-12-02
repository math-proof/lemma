import Lemma.Vector.GetAppend.eq.Get
open Vector


/--
attribute generated:
- [path](?lemma=Vector.GetAppend.eq.Get.of.Lt)
- [fin](?lemma=Vector.GetAppend.eq.Get.of.Lt.fin)
-/
@[path, fin]
private lemma main
-- given
  (h : i < n)
  (a : List.Vector α n)
  (b : List.Vector α m) :
-- imply
  (a ++ b)[i] = a[i] := by
-- proof
  let i : Fin n := ⟨i, h⟩
  have := GetAppend.eq.Get a b i
  simp_all
  assumption

@[path, Fun]
private lemma Fun
-- given
  (h : i < n)
  (a : Fin n → α)
  (b : Fin m → α) :
-- imply
  (a ++ b)[i] = a[i] := by
-- proof
  let i : Fin n := ⟨i, h⟩
  have := GetAppend.eq.Get.fun a b i
  simp_all
  assumption


-- created on 2025-05-31
-- updated on 2026-12-02
