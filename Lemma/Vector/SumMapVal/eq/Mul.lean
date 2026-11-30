import Lemma.Vector.MapVal.eq.Replicate
open Vector


@[path]
private lemma main
-- given
  (v : List.Vector (List.Vector α n) m) :
-- imply
  (v.val.map (List.length ∘ List.Vector.toList)).sum = m * n := by
-- proof
  have := MapVal.eq.Replicate v
  simp_all [List.sum_replicate]

@[path]
private lemma Fun
-- given
  (v : Fin m → Fin n → α) :
-- imply
  (v.val.map Function.length).sum = m * n := by
-- proof
  rw [MapVal.eq.Replicate.fun]
  simp [List.sum_replicate]


-- created on 2025-05-27
-- updated on 2026-11-30
