import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
-- given
  (h_n : n = n')
  (h_n' : n' = n'')
  (x : List.Vector α n) :
-- imply
  cast (congrArg (List.Vector α) h_n') (cast (congrArg (List.Vector α) h_n) x) = cast (by aesop) x := by
-- proof
  simp

@[path]
private lemma Fun
-- given
  (h_n : n = n')
  (h_n' : n' = n'')
  (x : Fin n → α) :
-- imply
  cast (congrArg (fun k => Fin k → α) h_n') (cast (congrArg (fun k => Fin k → α) h_n) x) = cast (by aesop) x := by
-- proof
  simp


-- created on 2026-01-10
-- updated on 2026-11-29
