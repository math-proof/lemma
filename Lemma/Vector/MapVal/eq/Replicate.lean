import Instance.Data.Vector.Vector


@[path]
private lemma main
-- given
  (v : List.Vector (List.Vector α n) m) :
-- imply
  v.val.map (List.length ∘ List.Vector.toList) = List.replicate m n := by
-- proof
  induction h : v using List.Vector.inductionOn with
  | nil =>
    rfl
  | cons ih =>
    simp_all [List.Vector.toList, List.replicate]

@[path]
private lemma Fun
-- given
  (v : Fin m → Fin n → α) :
-- imply
  v.val.map Function.length = List.replicate m n := by
-- proof
  simp only [Function.val]
  rw [List.map_ofFn]
  change List.ofFn (fun _ => n) = List.replicate m n
  rw [List.ofFn_const]


-- created on 2025-05-27
-- updated on 2026-11-29
