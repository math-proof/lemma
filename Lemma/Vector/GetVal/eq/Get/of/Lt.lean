import Theorem.Data.Vector.Basic
import Instance.Data.Fin.Fun


@[path]
private lemma main
  {i : ℕ}
-- given
  (h : i < n)
  (v : List.Vector α n):
-- imply
  have : i < v.val.length := by simp_all
  v.val[i] = v[i] :=
-- proof
  rfl

@[path]
private lemma Fun
  {i : ℕ}
-- given
  (h : i < n)
  (v : Fin n → α):
-- imply
  have : i < v.val.length := by simpa [Function.val] using h
  v.val[i] = v[i] := by
-- proof
  simp [Function.val]


-- created on 2025-05-27
-- updated on 2026-11-29
