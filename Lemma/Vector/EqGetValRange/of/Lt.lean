import Lemma.Vector.EqGetValRange
open Vector


@[path]
private lemma main
  {n : ℕ}
-- given
  (h : i < n) :
-- imply
  have : i < (List.Vector.range n).val.length := by simpa [List.Vector.length]
  (List.Vector.range n).val[i] = ⟨i, h⟩ := by
-- proof
  let i' : Fin n := ⟨i, h⟩
  have : i' = i := rfl
  have := EqGetValRange i'
  simp_all
  simp [i']

@[path]
private lemma Fun
  {n : ℕ}
-- given
  (h : i < n) :
-- imply
  have : i < (Function.range n).val.length := by simpa [Function.val]
  (Function.range n).val[i] = ⟨i, h⟩ := by
-- proof
  simp [Function.val, Function.range, List.getElem_ofFn]


-- created on 2025-07-05
-- updated on 2026-12-02
