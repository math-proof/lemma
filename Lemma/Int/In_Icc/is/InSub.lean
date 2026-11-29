import Lemma.Int.In_Icc.is.InAdd
import Lemma.Int.EqAddSub
open Int


/--
attribute generated:
- [path](?lemma=Int.In_Icc.is.InSub)
- [comm](?lemma=Int.In_Icc.is.InSub)
- [mp](?lemma=Int.In_Icc.is.InSub)
- [mpr](?lemma=Int.In_Icc.is.InSub)
- [mp.mt](?lemma=Int.In_Icc.is.InSub)
- [mpr.mt](?lemma=Int.In_Icc.is.InSub)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
  [AddGroup α]
  [Preorder α]
  [AddLeftMono α] [AddRightMono α]
-- given
  (x a b d : α) :
-- imply
  x ∈ Icc a b ↔ x - d ∈ Icc (a - d) (b - d) := by
-- proof
  constructor <;>
    intro h
  ·
    simp_all [Set.mem_Icc]
  ·
    have h := InAdd.of.In_Icc d h
    simp only [EqAddSub] at h
    assumption


-- created on 2018-04-12
