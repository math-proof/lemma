module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.ULDMotzkinNumberOfRankR.Part2
open MetaMathlibExt.ULDMotzkin
public section


/--
[uldMotzkinNumber_eq_card](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/ULDMotzkinNumberOfRankR.lean)
-/
@[path]
private lemma main
  {r : ℕ}
  {u : Fin r → ℕ}
  {l : ℕ}
  {d : Fin r → ℕ}
  {n : ℕ}
-- given
  (hr : r ≥ 1) :
-- imply
  uldMotzkinNumber r u l d hr n =
    Fintype.card { p : Fin n → ULDMotzkinStep r u l d //
    IsMotzkinPath r u l d hr n p } :=
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-11-30
