import Lemma.Int.Le0Mod.Ne_0
import Lemma.Nat.Ne.of.Gt
open Nat Int


@[path]
private lemma main
  {n d : ℤ}
-- given
  (h : d > 0) :
-- imply
  0 ≤ n % d := by
-- proof
  apply Le0Mod.Ne_0
  apply Ne.of.Gt
  assumption


-- created on 2025-03-18
-- updated on 2026-12-31
