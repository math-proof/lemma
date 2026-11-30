import Theorem.Data.List.Mul.Part4


@[path]
private lemma main
  {i : ℕ}
-- given
  (v : List.Vector α n)
  (hi : i < n)
  (_ : i < v.val.length) :
-- imply
  v.val[i] = v.get ⟨i, hi⟩ := by
-- proof
  exact rfl

@[path]
private lemma Fun
  {i : ℕ}
  {v : Fin n → α}
-- given
  (hi : i < n) :
-- imply
  v.val[i]'(by simpa [Function.val] using hi) = v ⟨i, hi⟩ := by
-- proof
  simp [Function.val]


-- created on 2026-10-07
-- updated on 2026-11-29
