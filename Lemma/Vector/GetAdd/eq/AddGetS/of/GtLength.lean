import Lemma.Vector.GetAdd.eq.AddGetS
open Vector


@[path]
private lemma main
  [Add α]
-- given
  (h : i < n)
  (a b : List.Vector α n) :
-- imply
  (a + b)[i] = a[i] + b[i] := by
-- proof
  let i' : Fin n := ⟨i, h⟩
  have h_i : i' = i := rfl
  have := GetAdd.eq.AddGetS a b i'
  simp_all

@[path]
private lemma Fun
  [Add α]
  {i : Fin n}
-- given
  (a b : Fin n → α) :
-- imply
  (a + b)[i] = a[i] + b[i] := by
-- proof
  rfl


-- created on 2025-07-20
-- updated on 2026-11-29
