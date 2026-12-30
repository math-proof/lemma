import Lemma.Hyperreal.InfiniteInfty
open Hyperreal


@[path]
private lemma main :
-- imply
  Hyperreal.omega → +∞ :=
-- proof
  InfinitePos.Infinite.Gt_0 InfiniteInfty GtInfty0


-- created on 2025-12-29
-- updated on 2026-12-30
