import Instance.Data.Vector.Vector


@[path]
private lemma main
  [Zero α]
  -- given
  (h : n = n') :
-- imply
  cast (congrArg (List.Vector α) h) 0 = 0 := by
-- proof
  aesop

@[path]
private lemma Fun
  [Zero α]
-- given
  (h : n = n') :
-- imply
  cast (congrArg (fun k => Fin k → α) h) 0 = 0 := by
-- proof
  aesop


-- created on 2025-11-30
-- updated on 2026-11-29
