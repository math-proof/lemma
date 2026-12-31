import Def.Data.List.List.Basic
import Lemma.Nat.EqAdd_Sub.of.Ge
open Nat


@[path]
private lemma main
  {s : List ℕ}
  {h₀ : List Slice}
-- given
  (h : h₀.length ≤ s.length) :
-- imply
  (h₀.enumerate.map (fun args ↦ args.snd.length s[args.fst]) ++ s.drop h₀.length).length = s.length := by
-- proof
  simp [List.enumerate]
  apply EqAdd_Sub.of.Ge h


-- created on 2025-06-02
-- updated on 2026-12-31
