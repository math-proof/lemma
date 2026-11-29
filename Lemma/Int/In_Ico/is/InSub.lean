import Lemma.Int.EqAddSub
import Lemma.Int.LeSubS.is.Le
import Lemma.Int.LtSubS.is.Lt
import Lemma.Set.InAdd.of.In_Ico
import Lemma.Set.In_Ico.is.Le.Lt
open Int Set


/--
attribute generated:
- [path](?lemma=Int.In_Ico.is.InSub)
- [comm](?lemma=Int.In_Ico.is.InSub)
- [mp](?lemma=Int.In_Ico.is.InSub)
- [mpr](?lemma=Int.In_Ico.is.InSub)
- [mp.mt](?lemma=Int.In_Ico.is.InSub)
- [mpr.mt](?lemma=Int.In_Ico.is.InSub)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
  [AddGroup α]
  [Preorder α]
  [AddLeftMono α] [AddRightMono α]
  [AddLeftStrictMono α] [AddRightStrictMono α]
-- given
  (x a b d : α) :
-- imply
  x ∈ Ico a b ↔ x - d ∈ Ico (a - d) (b - d) := by
-- proof
  constructor
  · intro h
    let ⟨h₀, h₁⟩ := Le.Lt.of.In_Ico h
    have h₀ := LeSubS.of.Le d h₀
    have h₁ := LtSubS.of.Lt d h₁
    exact In_Ico.of.Le.Lt h₀ h₁
  · intro h
    have h := InAdd.of.In_Ico h d
    simpa [EqAddSub] using h


-- created on 2026-08-08
