import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector


@[path]
private lemma main
  {s : List.Vector α n} :
-- imply
  s.map (fun x => x) = s := by
-- proof
  apply List.Vector.map_id

@[path]
private lemma Fun
  {s : Fin n → α} :
-- imply
  s.map (fun x => x) = s := by
-- proof
  rfl


-- created on 2024-07-01
-- updated on 2026-11-29
