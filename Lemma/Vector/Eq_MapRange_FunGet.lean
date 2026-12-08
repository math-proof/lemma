import Def.Data.Vector.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Vector


@[path]
private lemma main
-- given
  (v : List.Vector α m) :
-- imply
  v = (List.Vector.range m).map fun i : Fin m => v[i] := by
-- proof
  simp [List.Vector.map]
  simp only [List.Vector.range]
  simp only [GetElem.getElem]
  simp only [List.Vector.get]
  simp_all [List.map_pmap]
  let ⟨v, h_length⟩ := v
  congr
  ext i a
  grind

@[path]
private lemma Fun
  (v : Fin m → α) :
-- imply
  v = (Function.range m).map (fun i : Fin m => v[i]) := by
-- proof
  funext i
  simp [Function.range, Function.map]


-- created on 2025-05-10
-- updated on 2026-11-29
