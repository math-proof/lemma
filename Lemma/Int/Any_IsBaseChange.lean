import Mathlib
import Initialize.Tactic.Attr.Basic
import Lemma.FormalGroup.DrinfeldBasis
import Lemma.FormalGroup.NSeries
import Def.FormalGroup_PointTransport
open FormalGroup IsLocalRing


/--
[FormalGroup_exists_isBaseChange](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_FormalGroup_exists_isBaseChange.lean)
-/
@[path]
private lemma main
  [CommRing R] [CommRing S]
  {F : FormalGroup R}
  {f : R →+* S} :
-- imply
  ∃ G : FormalGroup S, F.IsBaseChange f G :=
  ⟨F.map f, rfl⟩


-- created on 2026-10-23
-- updated on 2026-12-22
