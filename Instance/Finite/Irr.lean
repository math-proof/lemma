module
public import Theorem.GroupTheory.BurnsidePaqb.CharacterOrthogonality.Part5
@[expose] public section


namespace BurnsidePaqb

section

variable (G : Type) [Group G] [Fintype G]

/-- Iso-classes form a finite type. -/
noncomputable instance [Finite G] : Finite (Irr G) := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [← not_infinite_iff_finite]
  intro hInf
  have e := Infinite.natEmbedding (Irr G)
  set N := Fintype.card G
  have hcard := cardBound G (Finset.map e (Finset.range (N + 1)))
  rw [Finset.card_map, Finset.card_range] at hcard
  omega

end

end BurnsidePaqb
