module
public import Abbrev.Analysis.Section_3_6
open Chapter3


@[symm]
public theorem Chapter3.SetTheory.Set.EqualCard.symm [SetTheory] {X Y : Chapter3.Set} (h : EqualCard X Y) :
  EqualCard Y X := by
  obtain ⟨f, hf⟩ := h
  exact ⟨(Equiv.ofBijective f hf).symm, (Equiv.ofBijective f hf).symm.bijective⟩
