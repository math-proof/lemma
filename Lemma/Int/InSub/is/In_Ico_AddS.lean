import Lemma.Int.In_Ico.is.InAdd
import Lemma.Int.In_Ico.is.InSub
open Int


/--
attribute generated:
- [path](?lemma=Int.InSub.is.In_Ico_AddS)
- [comm](?lemma=Int.InSub.is.In_Ico_AddS)
- [mp](?lemma=Int.InSub.is.In_Ico_AddS)
- [mpr](?lemma=Int.InSub.is.In_Ico_AddS)
-/
@[path, comm, mp, mpr]
private lemma main
  [AddGroup α]
  [Preorder α]
  [AddLeftMono α] [AddRightMono α]
  [AddLeftStrictMono α] [AddRightStrictMono α]
-- given
  (x a b d : α) :
-- imply
  x - d ∈ Ico a b ↔ x ∈ Ico (a + d) (b + d) := by
-- proof
  constructor
  · intro h
    have h := InAdd.of.In_Ico d h
    simpa [EqAddSub] using h
  · intro h
    have h := InSub.of.In_Ico d h
    simpa [EqSubAdd] using h


@[path, comm, mp, mpr]
private lemma left
  [AddCommGroup α]
  [Preorder α]
  [AddLeftMono α] [AddRightMono α]
  [AddLeftStrictMono α] [AddRightStrictMono α]
-- given
  (x a b d : α) :
-- imply
  x - d ∈ Ico a b ↔ x ∈ Ico (d + a) (d + b) := by
-- proof
  rw [main, add_comm d a, add_comm d b]


-- created on 2026-08-08
