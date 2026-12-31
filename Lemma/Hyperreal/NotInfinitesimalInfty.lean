import Lemma.Hyperreal.NotInfinite.Infinitesimal
import Lemma.Hyperreal.InfiniteInfty
open Hyperreal


@[path]
private lemma main :
-- imply
  ¬Hyperreal.omega → 0 :=
-- proof
  NotInfinitesimal.Infinite InfiniteInfty


-- created on 2025-12-16
