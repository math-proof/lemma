import Lemma.Int.FmodAdd.eq.Fmod.EqFmod
open Int


@[path]
private lemma main
  {n d : ℤ}
-- given
  (h : n.fmod d = 0)
  (m : ℤ) :
-- imply
  (n - m).fmod d = (-m).fmod d := by
-- proof
  have := FmodAdd.eq.Fmod.EqFmod h (-m)
  rwa [Add_Neg.eq.Sub] at this


-- created on 2025-03-30
-- updated on 2026-12-30
