import Initialize.Tactic.Attr.Basic
import Instance.Data.Fin.Fun


@[path]
private lemma main
  {v : List.Vector α n}
  {i : ℕ}
-- given
  (h : i < n) :
-- imply
  v[i] = v.get ⟨i, h⟩ := by
-- proof
  simp [GetElem.getElem]

@[path]
private lemma Fun
  {v : Fin n → α}
  {i : ℕ}
-- given
  (h : i < n) :
-- imply
  v[i] = v ⟨i, h⟩ := by
-- proof
  rfl


-- created on 2025-07-10
-- updated on 2026-11-29
