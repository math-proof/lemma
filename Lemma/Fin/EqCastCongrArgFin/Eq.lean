import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Fin.EqCastCongrArgFin.Eq)
- [comm](?lemma=Fin.EqCastCongrArgFin.Eq)
-/
@[path, comm]
private lemma main
-- given
  (h_n : m = n)
  (i : Fin n) :
-- imply
  cast (congrArg Fin h_n) ⟨i, by grind⟩ = i := by
-- proof
  aesop


-- created on 2025-05-23
-- updated on 2026-12-14
